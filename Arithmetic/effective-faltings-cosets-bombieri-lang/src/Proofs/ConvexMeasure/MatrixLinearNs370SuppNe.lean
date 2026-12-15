module

public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinear1870

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

namespace MatrixLinearNs2036
private def IsSuppNePred (D : ConvexMeasureNs90 W) (η l : ℝ) (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) (i : ℕ) (t : Finset ℕ) : W.M.F :=
  (core_arithmetic_prop_lem_1546 t (fun a => IsConvexMeasureExistsPred2 G (a ≠ i) (artinGaloisDef_1418 (matrix_linear_exists_lem g a))) ⊞₂ core_arithmetic_prop_lem_1546 t fun a => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 a))) ⊞₂
    convexMeasureDef_424 W (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) {g : MatrixLinearNs806 p j}
  {i : ℕ} {t : Finset ℕ}
include h hG
private theorem convex_measure_ne_of_supp_lem (hg : ∀ a, (matrix_linear_exists_lem g a).support ⊆ {a, i}) (hi : i ∈ t) :
    ConvexMeasureConeNs2 (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)) (core_arithmetic_prop_lem_1546 t fun a => IsConvexMeasureExistsPred2 G (a ≠ i) (artinGaloisDef_1418 (matrix_linear_exists_lem g a))) ∧
      ConvexMeasureConeNs2 (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)) (core_arithmetic_prop_lem_1546 t fun a => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 a))) :=
  ⟨(matrix_linear_eq_of_supp_lem_8 h hG g t _ fun a ha => (hg a).trans (Finset.insert_subset ha (by simpa using hi))).2,
    (matrix_linear_eq_of_supp_lem_16 h hG 1 t fun _ ha => Finsupp.support_single_subset.trans (by simpa using ha)).2⟩
private theorem convex_measure_prop_of_supp_lem (hg : ∀ a, (matrix_linear_exists_lem g a).support ⊆ {a, i}) (hi : i ∈ t) :
    ConvexMeasureConeNs26 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t) (IsSuppNePred D η l G g i t) :=
  have cone := (closed_disjoint_abs_exists_lem (X := W.M.F) (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)).1
  cone.box _ (cone.box _ ((convex_measure_ne_of_supp_lem h hG hg hi).1.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)) _
    ((convex_measure_ne_of_supp_lem h hG hg hi).2.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _))) _ (matrix_linear_iff_lem_1050 (W := W) _ ▸ matrix_linear_iff_lem_1192.1 (WittSubspaceNs122.matrix_linear_eq_lem_3086 _).2)
private theorem convex_measure_eq_of_supp_lem (hg : ∀ a, (matrix_linear_exists_lem g a).support ⊆ {a, i}) (hi : i ∈ t) {a : ℕ} (ha : a ∉ t)
    (e : matrix_linear_exists_lem g a = convexMeasureDef_40 a) : IsSuppNePred D η l G g i (insert a t) = IsSuppNePred D η l G g i t := by
  obtain ⟨f₁, f₂⟩ := convex_measure_ne_of_supp_lem h hG hg hi
  have u : MatrixLinearNs1134 (artinGaloisDef_1418 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p j)) := matrix_linear_eq_lem_2208 1 a
  have h_eq_hyp_6636 := supp_mem_of_zmod_lem h hG u
  have flat : ConvexMeasureFlatNs2 (insert a t) fun a => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 a)) :=
    convex_measure_eq_lem_4064 (Z := fun a => artinGaloisDef_1418 (matrix_linear_exists_lem 1 a)) (lin_indep_zmod_eq_lem_8 1 _) fun a _ => zmod_eq_lem_932 h hG (matrix_linear_eq_lem_2208 1 a)
  have top : IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p j)) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 {a})) := by
    rw [matrix_linear_eq_lem_1900, convex_measure_mem_lem_64, artinGaloisDef_1418, matrix_linear_eq_lem_716, ← (convex_measure_lt_lem_230 (polynomial_rings_le_lem_14 p j) _).top, matrix_linear_eq_lem_13914]
  have names : injDef_114 (p ^ (j + 1)) convexMeasureDef_470 (insert a t) = injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t ∪ injDef_114 (p ^ (j + 1)) convexMeasureDef_470 {a} := by
    rw [← Finset.image_union, Finset.union_comm, ← Finset.insert_eq]
  have h_le_hyp_1852 := (((closed_abs_eq_lem_2 _).1.box _ f₁ _ f₂).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)).mono (names.ge.trans' Finset.subset_union_left)
  have h_eq_hyp_4378 := ((convex_measure_eq_lem_6708 (W := W) ⟨_, convex_measure_eq_lem_6710 _⟩).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)).mono
    (names.ge.trans' Finset.subset_union_right)
  rw [IsSuppNePred, IsSuppNePred, (matrix_linear_eq_lem_14068 h hG g _ (· ≠ i)).matrix_linear_prop_lem_14 ha, flat.matrix_linear_prop_lem_14 ha,
    matrix_linear_eq_lem_11336 G (c := a ≠ i) fun e => ha (e ▸ hi), e,
    show matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) a = convexMeasureDef_40 a from rfl,
    (convex_measure_eq_lem_7626 (matrix_linear_eq_lem_13872 ha) h_eq_hyp_6636.coreArithmeticDef_824 h_eq_hyp_6636.val_fld_2454 h_eq_hyp_6636.box h_eq_hyp_6636.fix h_eq_hyp_6636.fix' f₁ f₂).2.2, hG.convex_measure_eq_lem_3322 h u, top,
    convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W _), ← matrix_linear_eq_lem_3702 h_le_hyp_1852 h_eq_hyp_4378, names, ← convex_measure_eq_of_disjoint_lem_68 (disjoint_supp_zmod_subset_lem (by simpa using ha))]
private theorem convex_measure_eq_of_supp_lem_6 (hg : ∀ a, (matrix_linear_exists_lem g a).support ⊆ {a, i}) (hi : i ∈ t) (e : ∀ a ∉ t, matrix_linear_exists_lem g a = convexMeasureDef_40 a)
    {t' : Finset ℕ} (ht : t ⊆ t') : IsSuppNePred D η l G g i t' = IsSuppNePred D η l G g i t := by
  rw [← Finset.union_eq_right.2 ht]
  clear ht
  induction t' using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a r _ ih =>
    rw [Finset.union_insert]
    by_cases ha : a ∈ t ∪ r
    · rw [Finset.insert_eq_of_mem ha, ih]
    · rw [convex_measure_eq_of_supp_lem h hG hg (Finset.mem_union_left r hi) ha (e a fun ha' => ha (Finset.mem_union_left r ha')), ih]

private theorem supp_iff_lem_78 {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) : ∃ (g : MatrixLinearNs806 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ a, a ∈ t ↔ φ (Finsupp.single a 1) ≠ 0) ∧ matrix_linear_exists_lem g i = convexMeasureDef_40 i ∧ (∀ a, (matrix_linear_exists_lem g a).support ⊆ {a, i}) ∧
    ∀ d, (∀ a, d ≤ a → φ (Finsupp.single a 1) = 0) → matrixLinearDef_254 D η l G 1 φ d = IsSuppNePred D η l G g i t := by
  obtain ⟨g, i, t, hi, ht, off, self, supp, ad⟩ := supp_iff_lem_28 (j := j) hφ
  refine ⟨g, i, t, hi, ht, self, supp, fun d hd => ?_⟩
  have sub : t ⊆ Finset.range d := fun a ha => Finset.mem_range.2 (lt_of_not_ge fun hda => (ht a).1 ha (hd a hda))
  have z : zmodZmodDef_114 G (LinearMap.ker φ ⊓ MatrixLinearNs2008 p d) d = core_arithmetic_prop_lem_1546 (Finset.range d) fun a => IsConvexMeasureExistsPred2 G (a ≠ i) (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) :=
    (matrix_linear_exists_lem_874 h hG (ad d sub)).trans (convex_measure_eq_lem_5068 fun a ha => if_congr (by simp [ha]) rfl rfl)
  obtain ⟨f₁, f₂⟩ := convex_measure_ne_of_supp_lem h hG supp (sub hi)
  rw [← convex_measure_eq_of_supp_lem_6 h hG supp hi off sub, matrixLinearDef_254, z, matrixLinearDef_200, IsSuppNePred]
  exact matrix_linear_eq_lem_3702 (f₁.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)) (f₂.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _))
end MatrixLinearNs2036
open MatrixLinearNs2036

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) {d : ℕ}
include h hG
variable {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ)
include hφ
theorem convex_measure_eq_lem_4614 (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) : IsMatrixLinearExistsPred62 D η l G φ = matrixLinearDef_254 D η l G 1 φ d := by
  obtain ⟨g, i, t, -, -, -, -, e⟩ := supp_iff_lem_78 h hG hφ
  have ex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [IsMatrixLinearExistsPred62, dite_eq_left ex, e _ ex.choose_spec, e d hd]
theorem convex_measure_eq_zero_lem_294 : ConvexMeasureConeNs14 (IsMatrixLinearExistsPred62 D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    ConvexMeasureConeNs26 (s.image fun i => val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i)) (IsMatrixLinearExistsPred62 D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  rw [convex_measure_eq_lem_4614 h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, on, polynomial_rings_prop_lem_2038, -⟩ := supp_ne_zero_lem_6 h hG (matrix_linear_le_lem_66 d)
    simpa [matrixLinearDef_254] using (convex_measure_prop_lem_938 matrix_linear_eq_lem_3368 ⟨(matrix_linear_le_lem_966 h hG le_rfl).1, _, matrix_linear_prop_of_submodule_zmod_lem h hG le_rfl⟩ ⟨coreArithmeticDef_824, _, on⟩
      (matrix_linear_le_lem_966 h hG inf_le_right).1 (polynomial_rings_prop_lem_2038 (LinearMap.ker φ ⊓ MatrixLinearNs2008 p d) d inf_le_right le_rfl) 1).2
  · obtain ⟨g, i, t, hi, ht, -, supp, e⟩ := supp_iff_lem_78 h hG hφ
    rw [e d hd]
    exact (convex_measure_prop_of_supp_lem h hG supp hi).mono (Finset.image_subset_image fun a ha => not_not.1 (mt (hs a) ((ht a).1 ha)))
theorem convex_measure_eventually_lem_18 : ∀ᶠ d in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (IsMatrixLinearExistsPred62 D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038, -⟩ := supp_ne_zero_lem_6 h hG (matrix_linear_le_lem_66 d)
  have par : ∀ ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d, CoreArithmeticNs3666.ConvexMeasureNs1122 (matrixLinearDef_200 D η l 1 d) (matrixLinearDef_644 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d) := fun ComplexAnalyticNs18 hB =>
    CoreArithmeticNs3666.ConvexMeasureNs1122.symm ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (polynomial_rings_prop_lem_2038 ComplexAnalyticNs18 d hB le_rfl))
  have bot := par ⊥ bot_le
  rw [convex_measure_eq_lem_4614 h hG hφ fun i hi => hd₀ i (hd.trans hi), matrixLinearDef_254, ← matrix_linear_le_lem_1788 h hG,
    CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 ((convex_measure_eq_lem_5090 _ _).trans matrix_linear_eq_lem_3368) (par _ inf_le_right) bot, (finrank_submodule_log_eq_lem h hG bot_le inf_le_right).1]
  rw [CoreArithmeticNs3666.ConvexMeasureNs1122, matrixLinearDef_644, (finrank_submodule_log_eq_lem h hG bot_le le_rfl).1] at bot
  rw [bot_inf_eq] at bot ⊢
  linarith
omit hφ in
theorem convex_measure_eq_lem_7048 (i : ℕ) : IsMatrixLinearExistsPred62 D η l G (Finsupp.lapply i) =
    G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 i)) ⊞₂ (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (convexMeasureDef_40 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W) := by
  have val : ∀ a, (Finsupp.lapply i : PolynomialRingsNs232 p) (Finsupp.single a 1) ≠ 0 ↔ a = i := fun a => by
    simp [Finsupp.single_apply]
  have log_eventually_lem_8 : ∀ a, i + 1 ≤ a → (Finsupp.lapply i : PolynomialRingsNs232 p) (Finsupp.single a 1) = 0 := fun a ha =>
    not_not.1 (mt (val a).1 (by omega))
  have hφ : MatrixLinearNs2146 p (Finsupp.lapply i) :=
    ⟨fun e => (val i).2 rfl (by rw [e, LinearMap.zero_apply]), eventually_atTop.2 ⟨i + 1, log_eventually_lem_8⟩⟩
  obtain ⟨g, i', t, hi, ht, self, supp, e⟩ := supp_iff_lem_78 h hG hφ
  obtain rfl : i' = i := (val i').1 ((ht i').1 hi)
  obtain rfl : t = {i'} := Finset.ext fun a => by rw [ht, val, Finset.mem_singleton]
  obtain ⟨f₁, f₂⟩ := convex_measure_ne_of_supp_lem h hG supp hi
  rw [convex_measure_eq_lem_4614 h hG hφ log_eventually_lem_8, e _ log_eventually_lem_8, IsSuppNePred, ← matrix_linear_eq_lem_3702 (f₁.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)) (f₂.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)),
    convex_measure_mem_lem_64, convex_measure_mem_lem_64, matrix_linear_eq_lem_232 G (by simp), self, injDef_114, Finset.image_singleton, WittSubspaceNs122.mvpoly_poly_eq_lem_14, convexMeasureDef_594, map_one,
    one_smul]
  rfl

end PlacedTensorLiouville.MatrixLinearNs370
