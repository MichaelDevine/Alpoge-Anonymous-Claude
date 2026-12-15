module

public import Proofs.MatrixLinear.MatrixLinearNs370SubmoduleZmodSubmodule

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs186
export _root_.PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs186 (tendsto_eq_lem_162)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs186
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544 (ConvexMeasureNs1300 Tag IsMatrixEqZeroPred8 convex_measure_prop_lem_798 convex_measure_eq_lem_5268 core_arithmetic_eq_lem_8044)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544 (convex_measure_iff_of_zmod_lem IsMatrixEqPred40)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544.Tag
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544.Tag (move)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544.Tag
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (matrix_linear_eq_lem_896 convex_measure_eq_lem_5268 convex_measure_prop_of_matrix_lem_34)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544

open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs826 Submodule

section h_step_hyp_7184

variable {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_of_matrix_lem_264 (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F)
    (α : ι → ℝ) : IsMatrixEqPred40 t (fun i => if c i then x i else y i) α =
      IsMatrixEqPred40 (fun k i => if c i then t k i else 0) x α ⊔
        IsMatrixEqPred40 (fun k i => if c i then 0 else t k i) y α := by
  simp only [IsMatrixEqPred40, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  split_ifs <;> simp only [CoreArithmeticNs170.Sub.suppSumDef] <;>
    rw [show Matrix.of (fun _ _ => (0 : K)) = (0 : Matrix κ Unit K) by ext; rfl,
      CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54] <;> simp

theorem matrix_linear_prop_lem_2514 (ψ : N.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), matrixLinearDef_900 (M := N) (ψ.app ι S) = matrixLinearDef_900 S) {a b : N.F}
    (o : FilteredRingGrading.ConvexMeasureShiftNs a b) (ha : matrix_linear_prop_lem_2170 ψ (hψ Unit) a = a) {x y x' y' : ι → N.F}
    (hx : ∀ i, matrix_linear_prop_lem_2170 ψ (hψ Unit) (x i) = x' i) (hy : ∀ i, matrix_linear_prop_lem_2170 ψ (hψ Unit) (y i) = y' i)
    (k : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 a b (x i) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b (y i))
    (k' : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 a b (x' i) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b (y' i)) (c : ι → Prop) [DecidablePred c]
    (t : Matrix κ ι K) (α : ι → ℝ) : matrixLinearDef_900 (IsMatrixEqPred40 t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      matrixLinearDef_900 (IsMatrixEqPred40 t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : FilteredRingGrading.ConvexMeasureShiftNs a (matrix_linear_prop_lem_2170 ψ (hψ Unit) b) := ha ▸ ConvexMeasureNs826.convex_measure_eq_lem_2072 ψ _ o
  have card_le_lem_444 := fun i => ConvexMeasureNs826.convex_measure_prop_lem_716 ψ (hψ Unit) o (k i).1
  have matrix_linear_eventually_of_submodule_lem_4 := fun i => ConvexMeasureNs826.convex_measure_prop_lem_716 ψ (hψ Unit) o (k i).2
  simp only [ha, hx, hy] at card_le_lem_444 matrix_linear_eventually_of_submodule_lem_4
  rw [← hψ κ (IsMatrixEqPred40 t (fun i => if c i then x i else y i ⊞₂ b) α), convex_measure_prop_lem_798 ψ (hψ Unit)]
  have e : (fun i => matrix_linear_prop_lem_2170 ψ (hψ Unit) (if c i then x i else y i ⊞₂ b)) =
      fun i => if c i then x' i else y' i ⊞₂ matrix_linear_prop_lem_2170 ψ (hψ Unit) b :=
    funext fun i => by split_ifs <;> simp [ConvexMeasureNs826.convex_measure_eq_lem_1150, hx, hy]
  rw [e, matrix_linear_eq_of_matrix_lem_264, matrix_linear_eq_of_matrix_lem_264]
  exact convex_measure_prop_of_matrix_lem_34 o o' x' y' (fun i => ⟨(k' i).1, card_le_lem_444 i⟩) (fun i => ⟨(k' i).2, matrix_linear_eventually_of_submodule_lem_4 i⟩) _ _ α α

end h_step_hyp_7184

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

theorem abs_eq_lem_326 {R : Type} [CommRing R] {g : MatrixLinearDigitsNs R} {d d' : ℕ} (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hd : d ≤ d') :
    MatrixLinearDigitsNs.ArtinGaloisNs846 g d' := by
  refine ⟨fun l hl => h.1 l (hd.trans hl), fun l hl => ?_⟩
  rcases lt_or_ge l d with hl' | hl'
  · exact (h.2 l hl').trans (Finset.range_subset_range.2 hd)
  · rw [h.1 l hl']
    exact Finsupp.support_single_subset.trans (by simpa using hl)

theorem supp_zmod_le_lem {g : MatrixLinearDigitsNs (ZMod p)} {d : ℕ} (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) :
    (MatrixLinearNs2008 p d).map g.1.toLinearMap ≤ MatrixLinearNs2008 p d := by
  conv_lhs => rw [MatrixLinearNs2008, Finsupp.supported_eq_span_single]
  rw [Submodule.map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact supp_iff_lem_10.2 (h.2 i (by simpa using hi))

theorem matrix_linear_eq_of_zmod_lem_20 {g : MatrixLinearDigitsNs (ZMod p)} {d : ℕ} (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (h' : MatrixLinearDigitsNs.ArtinGaloisNs846 g⁻¹ d) :
    (MatrixLinearNs2008 p d).map g.1.toLinearMap = MatrixLinearNs2008 p d := by
  exact le_antisymm (supp_zmod_le_lem h) fun v core_arithmetic_eq_lem_15176 =>
    ⟨(g⁻¹).1 v, supp_zmod_le_lem h' ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, g.1.apply_symm_apply v⟩

theorem matrix_linear_eq_of_lin_indep_submodule_lem_22 (d d' : ArtinGaloisStruct14 p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [span_singleton_le_iff_mem]
  · exact add_mem (mem_sup_left (mem_span_singleton_self d))
      (mem_sup_right (mem_span_singleton_self d'))
  · simpa using sub_mem (mem_sup_left (mem_span_singleton_self (d + d')))
      (mem_sup_right (mem_span_singleton_self d'))

private theorem zmod_eq_lem_306 {u v : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hu : φ u ≠ 0) (core_arithmetic_eq_lem_15176 : φ v = 0) :
    span (ZMod p) {u} ⊓ span (ZMod p) {v} = ⊥ := by
  refine eq_bot_iff.2 fun w ⟨hw, hw'⟩ => ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
  obtain ⟨c', hc⟩ := mem_span_singleton.1 hw'
  have e := congrArg φ hc
  rw [map_smul, map_smul, core_arithmetic_eq_lem_15176, _root_.smul_zero, smul_eq_mul] at e
  simp [(mul_eq_zero.1 e.symm).resolve_right hu]

def Tag.core_arithmetic_prop_lem_12 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (ArtinGaloisStruct14 p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ MatrixLinearNs2008 p d₀

def Tag.Below (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ MatrixLinearNs2008 p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0

theorem Tag.matrix_linear_eq_of_abs_lem : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.Below d₀ := by
  rintro (d | ⟨φ, hφ⟩)
  · exact supp_eventually_lem_14 d
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
    filter_upwards [eventually_ge_atTop N] with d₀ hd i hi using hN i (hd.trans hi)

theorem Tag.Below.combinatorics_graph_le_lem_32 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.Below d₀ → τ.core_arithmetic_prop_lem_12 d₀ ≤ MatrixLinearNs2008 p d₀ := by
  rintro (d | φ) h
  · exact (span_singleton_le_iff_mem _ _).2 h
  · exact inf_le_right

theorem Tag.abs_eq_lem_76 {d₀ : ℕ} {g : MatrixLinearNs2728 p} (hg : (MatrixLinearNs2008 p d₀).map g.1.toLinearMap = MatrixLinearNs2008 p d₀) :
    ∀ τ : Tag p, (τ.move g).core_arithmetic_prop_lem_12 d₀ = (τ.core_arithmetic_prop_lem_12 d₀).map g.1.toLinearMap := by
  rintro (d | φ)
  · simp [Tag.move, Tag.core_arithmetic_prop_lem_12, Submodule.map_span]
  · rw [Tag.move, Tag.core_arithmetic_prop_lem_12, Tag.core_arithmetic_prop_lem_12, Submodule.map_inf _ g.1.injective, hg,
      Submodule.map_equiv_eq_comap_symm, LinearMap.ker_comp]

variable {G : ConvexMeasureNs1340 W j} (T : TensorLiouvilleNs186 (convexMeasureDef_540 W j) (convexMeasureDef_100 G)) [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ}
  (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)

include h hG

theorem matrix_linear_eq_of_submodule_zmod_lem_10 {d₀ : ℕ} {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d₀) {g' : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p}
    (lift : ∀ a, g' (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a)) {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)}
    (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (e : h_submodule_hyp_56 = ComplexAnalyticNs18.map g'.toLinearMap) :
    T.b.convexMeasureDef_370 g (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) = submoduleZmodSubmoduleDef T h_submodule_hyp_56 ∧ T.b.convexMeasureDef_370 g (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18) = submoduleZmodDef_2 T d₀ h_submodule_hyp_56 := by
  have hρ : ∀ d, d₀ ≤ d → (convexMeasureDef_540 W j).convexMeasureDef_370 g (zmodZmodDef_114 G ComplexAnalyticNs18 d) = zmodZmodDef_114 G h_submodule_hyp_56 d := fun d hd => by
    rw [convex_measure_eq_lem_3716]
    exact matrix_linear_eq_lem_968 h hG (hB.trans (supp_iff_lem_18 hd)) (abs_eq_lem_326 hg hd) fun a => by
      rw [← lift, e]; simp [mem_map_equiv]
  have ev := (eventually_ge_atTop d₀).mono hρ
  refine ⟨?_, by rw [submoduleZmodDef_2, submoduleZmodDef_2, TensorLiouvilleNs186.tendsto_eq_lem_162, hρ d₀ le_rfl]⟩
  rw [submoduleZmodSubmoduleDef, submoduleZmodSubmoduleDef, T.prop_fld_298 g _ (matrix_linear_eq_lem_4468 h hG hB)]
  exact T.abs_eq_zero_lem_146 ((matrix_linear_eq_lem_4468 h hG hB').congr (ev.mono fun _ e => e.symm)) ev

theorem matrix_linear_eq_lem_9638 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.Below d₀ →
    Sum.elim (fun d => submoduleZmodSubmoduleDef T (span (ZMod p) {d})) (fun φ => T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ.1)) τ =
      if τ.isLeft then submoduleZmodSubmoduleDef T (τ.core_arithmetic_prop_lem_12 d₀) else submoduleZmodDef_2 T d₀ (τ.core_arithmetic_prop_lem_12 d₀) ⊞₂ IsSubmoduleZmodEqPred T D η l d₀ := by
  rintro (d | φ) hb
  · rfl
  · exact matrix_linear_eq_lem_1570 T h hG φ.2 hb

theorem zmod_eq_lem_242 :
    IsMatrixEqZeroPred8 (Sum.elim (fun d => submoduleZmodSubmoduleDef T (span (ZMod p) {d})) fun φ => T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ.1))
      (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  obtain ⟨d₀, ha, ha', hi, hi'⟩ := ((eventually_all.2 fun i => Tag.matrix_linear_eq_of_abs_lem (a i)).and
    ((eventually_all.2 fun i => Tag.matrix_linear_eq_of_abs_lem (Tag.move g (a i))).and
    ((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 (⟨g.1, g.2⟩ : MatrixLinearDigitsNs (ZMod p))).and
      (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 (⟨g.1, g.2⟩ : MatrixLinearDigitsNs (ZMod p))⁻¹)))).exists
  have combinatoricsGraphDef_90 := matrix_linear_eq_of_zmod_lem_20 hi hi'
  obtain ⟨b, -, hb, hl⟩ := surj_zmod_exists_lem (p := p) (n := j)
  obtain ⟨G', hG', core_arithmetic_prop_lem_2620⟩ := hl _ d₀ hi
  have lift : ∀ a, g.1 (zmodZmodDef_66 a) = zmodZmodDef_66 (G'.1 a) := fun a => by rw [← hb, hG']
  have s := fun i => Tag.Below.combinatorics_graph_le_lem_32 (ha i)
  have s' := fun i => Tag.Below.combinatorics_graph_le_lem_32 (ha' i)
  have mv := fun i => matrix_linear_eq_of_submodule_zmod_lem_10 T h hG core_arithmetic_prop_lem_2620 lift (s i) (s' i) (Tag.abs_eq_lem_76 combinatoricsGraphDef_90 (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  have pe' := fun i => matrix_linear_eq_lem_9638 T h hG (ha' i)
  simp only [left] at pe'
  simp only [fun i => matrix_linear_eq_lem_9638 T h hG (ha i), pe']
  exact matrix_linear_prop_lem_2514 (T.b.hom G') (T.b.matrixLinearDef_900 G') (matrix_linear_le_lem_1612 T h hG d₀)
    (matrix_linear_eq_of_submodule_zmod_lem_10 T h hG core_arithmetic_prop_lem_2620 lift le_rfl le_rfl combinatoricsGraphDef_90.symm).2 (fun i => (mv i).1) (fun i => (mv i).2)
    (fun i => ⟨matrix_linear_eq_zero_lem_1392 T h hG (s i), matrix_linear_le_lem_444 T h hG (s i)⟩)
    (fun i => ⟨matrix_linear_eq_zero_lem_1392 T h hG (s' i), matrix_linear_le_lem_444 T h hG (s' i)⟩)
    (fun i => (a i).isLeft = true) t α

theorem zmod_prop_lem_70 {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) :
    FilteredRingGrading.ConvexMeasureShiftNs (submoduleZmodSubmoduleDef T (span (ZMod p) {d})) (T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ)) := by
  obtain ⟨d₀, hd₀, hb⟩ := ((supp_eventually_lem_14 d).and (Tag.matrix_linear_eq_of_abs_lem (.inr ⟨φ, hφ⟩))).exists
  have hB := (span_singleton_le_iff_mem _ _).2 hd₀
  rw [matrix_linear_eq_lem_1570 T h hG hφ hb]
  refine matrix_linear_prop_lem_1962 T h hG hB inf_le_right (eq_bot_iff.2 ?_)
    (matrix_linear_eq_of_submodule_zmod_lem_14 hB (mem_span_singleton_self d) hd)
  rintro v ⟨core_arithmetic_eq_lem_15176, hv', -⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 core_arithmetic_eq_lem_15176
  simp_all [LinearMap.mem_ker]

theorem zmod_eq_lem_1024 :
    ConvexMeasureNs1300 (fun d => submoduleZmodSubmoduleDef T (span (ZMod p) {d})) fun φ => T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ) := by
  have z : (0 : ℕ) < 2 := two_pos
  have w : (1 : ℕ) < 2 := one_lt_two
  have hb : ∀ k, k < 2 → ∀ i, 2 ≤ i → IsZmodEventuallyPred p k (Finsupp.single i 1) = 0 :=
    fun k hk i hi => (matrix_linear_eq_lem_896 k i).trans (if_neg (by omega))
  have H0 := matrix_linear_eq_lem_1570 T h hG (convex_measure_eq_lem_5268 0) (hb 0 z)
  have H1 := matrix_linear_eq_lem_1570 T h hG (convex_measure_eq_lem_5268 1) (hb 1 w)
  have h_le_hyp_11360 := matrix_linear_eq_lem_1570 T h hG core_arithmetic_eq_lem_8044 (d₀ := 2) fun i hi => by
    simp [hb 0 z i hi, hb 1 w i hi]
  have m : ∀ i, i < 2 → span (ZMod p) {e p i} ≤ MatrixLinearNs2008 p 2 :=
    fun i hi => (span_singleton_le_iff_mem _ _).2 (supp_eventually_lem_2 hi)
  have injDef_44 : ∀ i k, i ≠ k → k < 2 → e p k ∈ LinearMap.ker (IsZmodEventuallyPred p i) ⊓ MatrixLinearNs2008 p 2 :=
    fun i k hik hk => ⟨by simp [LinearMap.mem_ker, matrix_linear_eq_lem_896, hik], supp_eventually_lem_2 hk⟩
  have submoduleMatrixSubmoduleDef := matrix_linear_eq_of_submodule_zmod_lem_14 inf_le_right (injDef_44 0 1 zero_ne_one w) (φ := IsZmodEventuallyPred p 1) (by simp [matrix_linear_eq_lem_896])
  have norm_exists_of_closed_lem := zmod_eq_lem_306 (φ := IsZmodEventuallyPred p 0) (u := e p 0) (v := e p 1) (by simp [matrix_linear_eq_lem_896])
    (by simp [matrix_linear_eq_lem_896])
  have artin_galois_prop_of_ideal_lem_22 := finrank_eq_zero_lem_12 T h hG (m 0 z) (m 1 w) norm_exists_of_closed_lem
  refine ⟨?_, zmod_eq_lem_242 T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_, matrix_linear_eq_zero_lem_108 T h hG (m 0 z),
    zmod_prop_lem_70 T h hG (convex_measure_eq_lem_5268 0) (by simp [matrix_linear_eq_lem_896]), artin_galois_prop_of_ideal_lem_22, ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_eq_bot.2 rfl, matrix_linear_eq_zero_lem_856 T h hG]
  · rw [span_singleton_smul_eq (isUnit_iff_ne_zero.2 hc)]
  · obtain ⟨d₀, hd⟩ := (Tag.matrix_linear_eq_of_abs_lem (.inr ⟨φ, hφ⟩ : Tag p)).exists
    have hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0 := hd
    rw [matrix_linear_eq_lem_1570 T h hG ((convex_measure_iff_of_zmod_lem hc).2 hφ) (fun i hi => by simp [hd i hi]), matrix_linear_eq_lem_1570 T h hG hφ hd,
      LinearMap.ker_smul _ _ hc]
  · have o := zmod_prop_lem_70 T h hG (convex_measure_eq_lem_5268 1) (d := e p 1) (by simp [matrix_linear_eq_lem_896])
    have n0 : 0 ≤ tensorLiouvilleDef_126 (submoduleZmodSubmoduleDef T (span (ZMod p) {e p 0})) (T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G (IsZmodEventuallyPred p 1))) := by
      rw [H1]
      exact matrix_linear_le_lem_2280 T h hG
        ((span_singleton_le_iff_mem _ _).2 (injDef_44 1 0 one_ne_zero z)) inf_le_right
    linarith [FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_230 o (submoduleZmodSubmoduleDef T (span (ZMod p) {e p 0}))]
  · rw [H0, H1]
    exact core_arithmetic_ne_zero_lem_404 T h hG inf_le_right inf_le_right submoduleMatrixSubmoduleDef
  · have h_step_hyp_40066 : span (ZMod p) {e p 0 + e p 1} ≤ MatrixLinearNs2008 p 2 :=
      (span_singleton_le_iff_mem _ _).2 (add_mem (supp_eventually_lem_2 z) (supp_eventually_lem_2 w))
    rw [matrix_linear_eq_lem_12574 T h hG h_step_hyp_40066 (m 1 w) (zmod_eq_lem_306 (φ := IsZmodEventuallyPred p 0) (by simp [matrix_linear_eq_lem_896]) (by simp [matrix_linear_eq_lem_896])),
      matrix_linear_eq_lem_12574 T h hG (m 0 z) (m 1 w) norm_exists_of_closed_lem, matrix_linear_eq_of_lin_indep_submodule_lem_22]
  · have mvpoly_poly_le_lem_104 := (sup_comm _ _).trans (matrix_linear_eq_of_submodule_zmod_lem_14 inf_le_right (injDef_44 1 0 one_ne_zero z)
      (φ := IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) (by simp [matrix_linear_eq_lem_896]))
    have h_step_hyp_46456 : LinearMap.ker (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) ⊓ MatrixLinearNs2008 p 2 ⊓ (LinearMap.ker (IsZmodEventuallyPred p 1) ⊓ MatrixLinearNs2008 p 2)
        = LinearMap.ker (IsZmodEventuallyPred p 0) ⊓ MatrixLinearNs2008 p 2 ⊓ (LinearMap.ker (IsZmodEventuallyPred p 1) ⊓ MatrixLinearNs2008 p 2) := by
      ext v
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> simp_all
    rw [h_le_hyp_11360, H1, H0, matrix_linear_eq_lem_5258 T h hG inf_le_right inf_le_right,
      matrix_linear_eq_lem_5258 T h hG inf_le_right inf_le_right, mvpoly_poly_le_lem_104, submoduleMatrixSubmoduleDef, h_step_hyp_46456]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
