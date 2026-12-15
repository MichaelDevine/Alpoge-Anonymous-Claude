module

public import Proofs.MatrixLinear.MatrixLinearNs2544SubmoduleZmodSubmodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs826 Submodule

section h_step_hyp_7184
variable {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_of_matrix_lem_264 (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F) (α : ι → ℝ) :
    IsMatrixEqPred40 t (fun i => if c i then x i else y i) α =
      IsMatrixEqPred40 (fun k i => if c i then t k i else 0) x α ⊔ IsMatrixEqPred40 (fun k i => if c i then 0 else t k i) y α := by
  have zero : ∀ U : N.Sub Unit, CoreArithmeticNs170.Sub.suppSumDef (fun _ : κ => (0 : K)) U = ⊥ := fun U => CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54 U
  simp only [IsMatrixEqPred40, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  by_cases hc : c i <;> simp [hc, zero]

theorem matrix_linear_prop_lem_2514 (ψ : N.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), matrixLinearDef_900 (M := N) (ψ.app ι S) = matrixLinearDef_900 S) {a b : N.F} (o : FilteredRingGrading.ConvexMeasureShiftNs a b)
    (ha : matrix_linear_prop_lem_2170 ψ (hψ Unit) a = a) {x y x' y' : ι → N.F} (hx : ∀ i, matrix_linear_prop_lem_2170 ψ (hψ Unit) (x i) = x' i)
    (hy : ∀ i, matrix_linear_prop_lem_2170 ψ (hψ Unit) (y i) = y' i) (k : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 a b (x i) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b (y i))
    (k' : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 a b (x' i) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b (y' i)) (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K)
    (α : ι → ℝ) : matrixLinearDef_900 (IsMatrixEqPred40 t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      matrixLinearDef_900 (IsMatrixEqPred40 t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : FilteredRingGrading.ConvexMeasureShiftNs a (matrix_linear_prop_lem_2170 ψ (hψ Unit) b) := by simpa only [ha] using (convex_measure_iff_lem_266 ψ (hψ Unit)).2 o
  have IsSumEqZeroPred6 : ∀ {z}, FilteredRingGrading.WittSubspacePointsNs4 a b z → FilteredRingGrading.WittSubspacePointsNs4 a (matrix_linear_prop_lem_2170 ψ (hψ Unit) b) (matrix_linear_prop_lem_2170 ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using ConvexMeasureNs826.convex_measure_prop_lem_716 ψ (hψ Unit) o hz
  rw [← hψ κ (IsMatrixEqPred40 t (fun i => if c i then x i else y i ⊞₂ b) α), convex_measure_prop_lem_798 ψ (hψ Unit)]
  simp only [apply_ite (matrix_linear_prop_lem_2170 ψ (hψ Unit)), ConvexMeasureNs826.convex_measure_eq_lem_1150, hx, hy, matrix_linear_eq_of_matrix_lem_264]
  exact convex_measure_prop_of_matrix_lem_34 o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ IsSumEqZeroPred6 (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ IsSumEqZeroPred6 (k i).2⟩)
    _ _ α α
end h_step_hyp_7184

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

theorem abs_eq_lem_326 {R : Type} [CommRing R] {g : MatrixLinearDigitsNs R} {d d' : ℕ} (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hd : d ≤ d') : MatrixLinearDigitsNs.ArtinGaloisNs846 g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | IsSumExistsPred28
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i IsSumExistsPred28]
    exact Finsupp.support_single_subset.trans (by simpa using hi)
theorem supp_zmod_le_lem {g : MatrixLinearDigitsNs (ZMod p)} {d : ℕ} (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : (MatrixLinearNs2008 p d).map g.1.toLinearMap ≤ MatrixLinearNs2008 p d := by
  nth_rw 1 [MatrixLinearNs2008]
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact supp_iff_lem_10.2 (h.2 i (by simpa using hi))
theorem matrix_linear_eq_of_zmod_lem_20 {g : MatrixLinearDigitsNs (ZMod p)} {d : ℕ} (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (h' : MatrixLinearDigitsNs.ArtinGaloisNs846 g⁻¹ d) :
    (MatrixLinearNs2008 p d).map g.1.toLinearMap = MatrixLinearNs2008 p d :=
  le_antisymm (supp_zmod_le_lem h) fun v core_arithmetic_eq_lem_15176 => ⟨_, supp_zmod_le_lem h' (mem_map_of_mem core_arithmetic_eq_lem_15176), g.1.apply_symm_apply v⟩

theorem matrix_linear_eq_of_lin_indep_submodule_lem_22 (d d' : ArtinGaloisStruct14 p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  have right : ∀ v : ArtinGaloisStruct14 p, d' ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_right (mem_span_singleton_self _)
  have left : ∀ v : ArtinGaloisStruct14 p, v ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_left (mem_span_singleton_self _)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem (left d) (right d)
  · simpa using sub_mem (left (d + d')) (right (d + d'))

def Tag.core_arithmetic_prop_lem_12 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (ArtinGaloisStruct14 p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ MatrixLinearNs2008 p d₀
def Tag.Below (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ MatrixLinearNs2008 p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0
theorem Tag.matrix_linear_eq_of_abs_lem : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.Below d₀
  | .inl d => supp_eventually_lem_14 d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2
theorem Tag.Below.combinatorics_graph_le_lem_32 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.Below d₀ → τ.core_arithmetic_prop_lem_12 d₀ ≤ MatrixLinearNs2008 p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right
theorem Tag.abs_eq_lem_76 {d₀ : ℕ} {g : MatrixLinearNs2728 p} (hg : (MatrixLinearNs2008 p d₀).map g.1.toLinearMap = MatrixLinearNs2008 p d₀) :
    ∀ τ : Tag p, (τ.move g).core_arithmetic_prop_lem_12 d₀ = (τ.core_arithmetic_prop_lem_12 d₀).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, Tag.core_arithmetic_prop_lem_12, map_span]
  | .inr φ => by
    rw [Tag.move, Tag.core_arithmetic_prop_lem_12, Tag.core_arithmetic_prop_lem_12, map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]

variable {G : ConvexMeasureNs1340 W j} (T : TensorLiouvilleNs186 (convexMeasureDef_540 W j) (convexMeasureDef_100 G)) [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l)
  (hG : CoreArithmeticNs3170 D η l j G)
include h hG

theorem matrix_linear_eq_of_submodule_zmod_lem_10 {d₀ : ℕ} {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d₀) {g' : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p}
    (lift : ∀ a, g' (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a)) {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀)
    (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (e : h_submodule_hyp_56 = ComplexAnalyticNs18.map g'.toLinearMap) :
    T.b.convexMeasureDef_370 g (submoduleZmodSubmoduleDef T ComplexAnalyticNs18) = submoduleZmodSubmoduleDef T h_submodule_hyp_56 ∧ T.b.convexMeasureDef_370 g (submoduleZmodDef_2 T d₀ ComplexAnalyticNs18) = submoduleZmodDef_2 T d₀ h_submodule_hyp_56 := by
  have move : ∀ d, d₀ ≤ d → (convexMeasureDef_540 W j).convexMeasureDef_370 g (zmodZmodDef_114 G ComplexAnalyticNs18 d) = zmodZmodDef_114 G h_submodule_hyp_56 d := fun d hd => by
    rw [convex_measure_eq_lem_3716]
    refine matrix_linear_eq_lem_968 h hG (hB.trans (supp_iff_lem_18 hd)) (abs_eq_lem_326 hg hd) fun a => ?_
    rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, by rw [submoduleZmodDef_2, T.tendsto_eq_lem_162, move d₀ le_rfl, submoduleZmodDef_2]⟩
  rw [submoduleZmodSubmoduleDef, T.prop_fld_298 g _ (matrix_linear_eq_lem_4468 h hG hB), submoduleZmodSubmoduleDef,
    T.abs_eq_zero_lem_146 (matrix_linear_eq_lem_4468 h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)]

theorem matrix_linear_eq_lem_9638 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.Below d₀ →
    Sum.elim (fun d => submoduleZmodSubmoduleDef T (span (ZMod p) {d})) (fun φ => T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ.1)) τ =
      if τ.isLeft then submoduleZmodSubmoduleDef T (τ.core_arithmetic_prop_lem_12 d₀) else submoduleZmodDef_2 T d₀ (τ.core_arithmetic_prop_lem_12 d₀) ⊞₂ IsSubmoduleZmodEqPred T D η l d₀
  | .inl _, _ => rfl
  | .inr φ, hφ => matrix_linear_eq_lem_1570 T h hG φ.2 hφ

theorem zmod_eq_lem_242 : IsMatrixEqZeroPred8 (Sum.elim (fun d => submoduleZmodSubmoduleDef T (span (ZMod p) {d})) fun φ => T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ.1))
    (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀ : MatrixLinearDigitsNs (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g₀).and (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g₀⁻¹)).and
    (eventually_all.2 fun i => (Tag.matrix_linear_eq_of_abs_lem (a i)).and (Tag.matrix_linear_eq_of_abs_lem (Tag.move g (a i))))).exists
  obtain ⟨IsPolynomialRingsExistsPred102, -, h_step_hyp_40868, lift⟩ := surj_zmod_exists_lem (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g₀ d₀ in₁
  have core_arithmetic_eq_lem_3856 : ∀ v, g.1 (zmodZmodDef_66 v) = zmodZmodDef_66 (g₁.1 v) := fun v => by rw [← h_step_hyp_40868, e]
  have mapA : (MatrixLinearNs2008 p d₀).map g.1.toLinearMap = MatrixLinearNs2008 p d₀ := matrix_linear_eq_of_zmod_lem_20 in₁ in₂
  have move := fun i => matrix_linear_eq_of_submodule_zmod_lem_10 T h hG hg₁ core_arithmetic_eq_lem_3856 (below i).1.combinatorics_graph_le_lem_32 (below i).2.combinatorics_graph_le_lem_32 (Tag.abs_eq_lem_76 mapA (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  simp only [fun i => matrix_linear_eq_lem_9638 T h hG (below i).1, fun i => matrix_linear_eq_lem_9638 T h hG (below i).2, left]
  exact matrix_linear_prop_lem_2514 (T.b.hom g₁) (T.b.matrixLinearDef_900 g₁) (matrix_linear_le_lem_1612 T h hG d₀)
    (matrix_linear_eq_of_submodule_zmod_lem_10 T h hG hg₁ core_arithmetic_eq_lem_3856 le_rfl le_rfl mapA.symm).2 (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨matrix_linear_eq_zero_lem_1392 T h hG (below i).1.combinatorics_graph_le_lem_32, matrix_linear_le_lem_444 T h hG (below i).1.combinatorics_graph_le_lem_32⟩)
    (fun i => ⟨matrix_linear_eq_zero_lem_1392 T h hG (below i).2.combinatorics_graph_le_lem_32, matrix_linear_le_lem_444 T h hG (below i).2.combinatorics_graph_le_lem_32⟩) _ t α

theorem zmod_prop_lem_70 {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) :
    FilteredRingGrading.ConvexMeasureShiftNs (submoduleZmodSubmoduleDef T (span (ZMod p) {d})) (T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ)) := by
  obtain ⟨d₀, h₁, h₂⟩ := ((supp_eventually_lem_14 d).and (eventually_forall_ge_atTop.2 hφ.2)).exists
  have hB := (span_singleton_le_iff_mem _ _).2 h₁
  rw [matrix_linear_eq_lem_1570 T h hG hφ h₂]
  refine matrix_linear_prop_lem_1962 T h hG hB inf_le_right ?_ (matrix_linear_eq_of_submodule_zmod_lem_14 hB (mem_span_singleton_self d) hd)
  refine ((disjoint_span_singleton' (by rintro rfl; simp at hd)).2 fun hm => hd ?_).symm.eq_bot
  exact (mem_inf.1 hm).1

theorem zmod_eq_lem_1024 : ConvexMeasureNs1300 (fun d => submoduleZmodSubmoduleDef T (span (ZMod p) {d})) fun φ => T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ) := by
  have e₀ := convex_measure_eq_lem_5268 (p := p) 0
  have e₁ := convex_measure_eq_lem_5268 (p := p) 1
  have s₀ : ∀ i, 2 ≤ i → IsZmodEventuallyPred p 0 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have s₁ : ∀ i, 2 ≤ i → IsZmodEventuallyPred p 1 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have m₀ : e p 0 ∈ MatrixLinearNs2008 p 2 := supp_eventually_lem_2 (by omega)
  have m₁ : e p 1 ∈ MatrixLinearNs2008 p 2 := supp_eventually_lem_2 (by omega)
  have line : ∀ {v}, v ∈ MatrixLinearNs2008 p 2 → span (ZMod p) {v} ≤ MatrixLinearNs2008 p 2 := (span_singleton_le_iff_mem _ _).2
  have norm_exists_of_closed_lem : ∀ {v : ArtinGaloisStruct14 p}, IsZmodEventuallyPred p 0 v ≠ 0 → span (ZMod p) {v} ⊓ span (ZMod p) {e p 1} = ⊥ := fun {v} core_arithmetic_eq_lem_15176 => by
    refine ((disjoint_span_singleton' (by rintro rfl; simp at core_arithmetic_eq_lem_15176)).2 fun hm => core_arithmetic_eq_lem_15176 ?_).symm.eq_bot
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hm
    simp [IsZmodEventuallyPred, e]
  have h_eq_hyp_6624 := norm_exists_of_closed_lem (v := e p 0) (by simp [IsZmodEventuallyPred, e])
  have sup : ∀ {φ : PolynomialRingsNs232 p}, φ (e p 0) ≠ 0 →
      LinearMap.ker φ ⊓ MatrixLinearNs2008 p 2 ⊔ LinearMap.ker (IsZmodEventuallyPred p 1) ⊓ MatrixLinearNs2008 p 2 = MatrixLinearNs2008 p 2 := fun hφ => by
    rw [sup_comm]
    exact matrix_linear_eq_of_submodule_zmod_lem_14 inf_le_right (v := e p 0) ⟨by simp [IsZmodEventuallyPred, e], m₀⟩ hφ
  have h_eq_hyp_3790 := sup (φ := IsZmodEventuallyPred p 0) (by simp [IsZmodEventuallyPred, e])
  have prop_fld_870 := finrank_eq_zero_lem_12 T h hG (line m₀) (line m₁) h_eq_hyp_6624
  refine ⟨by simpa using matrix_linear_eq_zero_lem_856 T h hG, zmod_eq_lem_242 T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_,
    matrix_linear_eq_zero_lem_108 T h hG (line m₀), zmod_prop_lem_70 T h hG e₀ (by simp [IsZmodEventuallyPred, e]), prop_fld_870, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_smul_eq hc.isUnit]
  · obtain ⟨d₀, hd⟩ := (eventually_forall_ge_atTop.2 hφ.2).exists
    rw [matrix_linear_eq_lem_1570 T h hG hφ hd, matrix_linear_eq_lem_1570 T h hG ((convex_measure_iff_of_zmod_lem hc).2 hφ) (d₀ := d₀) fun i hi => by
      rw [LinearMap.smul_apply, show φ (Finsupp.single i 1) = 0 from hd i hi, _root_.smul_zero],
      LinearMap.ker_smul _ _ hc]
  · simpa only [prop_fld_870, zero_add] using
      (zmod_prop_lem_70 T h hG e₁ (d := e p 1) (by simp [IsZmodEventuallyPred, e])).convex_measure_iff_lem_230 (submoduleZmodSubmoduleDef T (span (ZMod p) {e p 0}))
  · rw [matrix_linear_eq_lem_1570 T h hG e₁ s₁]
    exact matrix_linear_le_lem_2280 T h hG ((span_singleton_le_iff_mem _ _).2 ⟨by simp [IsZmodEventuallyPred, e], m₀⟩) inf_le_right
  · rw [matrix_linear_eq_lem_1570 T h hG e₀ s₀, matrix_linear_eq_lem_1570 T h hG e₁ s₁]
    exact core_arithmetic_ne_zero_lem_404 T h hG inf_le_right inf_le_right h_eq_hyp_3790
  · rw [matrix_linear_eq_lem_12574 T h hG (line (add_mem m₀ m₁)) (line m₁) (norm_exists_of_closed_lem (by simp [IsZmodEventuallyPred, e])),
      matrix_linear_eq_lem_12574 T h hG (line m₀) (line m₁) h_eq_hyp_6624, matrix_linear_eq_of_lin_indep_submodule_lem_22]
  · rw [matrix_linear_eq_lem_1570 T h hG e₀ s₀, matrix_linear_eq_lem_1570 T h hG e₁ s₁, matrix_linear_eq_lem_1570 T h hG core_arithmetic_eq_lem_8044 (d₀ := 2) fun i hi => by
      rw [LinearMap.add_apply, s₀ i hi, s₁ i hi, add_zero], matrix_linear_eq_lem_5258 T h hG inf_le_right inf_le_right,
      matrix_linear_eq_lem_5258 T h hG inf_le_right inf_le_right, h_eq_hyp_3790, sup (by simp [IsZmodEventuallyPred, e])]
    congr 5
    ext v
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, -⟩ <;> simp_all

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
