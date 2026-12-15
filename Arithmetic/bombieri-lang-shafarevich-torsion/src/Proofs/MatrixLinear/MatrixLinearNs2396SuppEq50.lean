module
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic454
public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinear1870
public import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs962PolynomialRingsLe

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2396
open CoreArithmeticNs3666 MatrixLinearNs370 MatrixLinearNs2036
variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {d : ℕ}
  {N C C' : CoreArithmeticNs3798 p m}

theorem supp_eq_lem_50 (d : ℕ) : low p m d = prod_eq_lem_8 (1 : MatrixLinearNs806 p m) fun _ : Fin d => m + 1 := by
  ext a
  rw [zmod_iff_lem_32 fun _ => le_rfl, low, Finsupp.mem_supported']
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and, Set.mem_Iio, not_lt]
  rfl

theorem disjoint_supp_le_lem {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem submodule_disjoint_mem_lem (d : ℕ) : Disjoint (low p m d) (.span _ {convexMeasureDef_40 d}) :=
  (matrix_linear_eq_lem_5858 d).disjoint.mono_right (Submodule.span_mono (by rintro _ rfl; exact ⟨d, Set.self_mem_Ici, rfl⟩))

theorem matrix_linear_eq_lem_11876 (h : convexMeasureDef_40 d ∈ C) : C ⊓ low p m (d + 1) = .span _ {convexMeasureDef_40 d} ⊔ C ⊓ low p m d := by
  have e : low p m (d + 1) = .span _ {convexMeasureDef_40 d} ⊔ low p m d := by
    rw [low, low, show Set.Iio (d + 1) = {d} ∪ Set.Iio d by ext; simp, Finsupp.supported_union,
      Finsupp.supported_eq_span_single _ {d}, Set.image_singleton]
  rw [e, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h), inf_comm]

theorem matrix_linear_eq_lem_1356 (h : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) (h' : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = (C ⊓ low p m d ⊔ C' ⊓ low p m d) ⊔ log_eventually_lem_8 1 d := by
    rw [sup_sup_distrib_right, ← matrix_linear_le_lem_104 h, ← matrix_linear_le_lem_104 h']
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), (matrix_linear_eq_lem_5858 d).symm.inf_eq_bot, sup_bot_eq]

theorem matrix_linear_le_lem_2002 (h : N.FG) (C : CoreArithmeticNs3798 p m) : logDef_34 N C = logDef_34 N ⊥ - logDef_34 (N ⊓ C) ⊥ := by
  rw [matrix_linear_eq_lem_1192 bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h), matrix_linear_eq_lem_11864, add_sub_cancel_right]

theorem matrix_linear_eq_lem_2210 (h : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) : logDef_34 ⊤ C = logDef_34 (low p m d) ⊥ - logDef_34 (C ⊓ low p m d) ⊥ := by
  have top : low p m d ⊔ C = ⊤ :=
    top_le_iff.1 ((matrix_linear_eq_lem_5858 d).sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right.trans (matrix_linear_le_lem_104 h).ge) _))
  rw [← top, submodule_le_lem_234, matrix_linear_le_lem_2002 (matrix_linear_le_lem_1164 d), inf_comm]

theorem matrix_linear_eq_lem_9798 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) :
    primeIntegralPrimeDef p γ γ + primeIntegralPrimeDef p γ (lam • primeDef_52 p - γ) = lam * primeIntegralPrimeDef_2 p γ := by
  rw [← convex_measure_eq_lem_2398 hγ.1 ((convex_measure_subset_lem_40.smul lam).core_arithmetic_prop_lem_12 hγ.1.1).1 hγ.1, primeIntegralPrimeDef, primeIntegralPrimeDef_2, ← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp [primeDef_52, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem matrix_linear_eq_lem_8334 (l : ℕ) : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := matrix_linear_eq_lem_3944 ι 1 l

theorem matrix_linear_lt_lem_292 (s : Finset ℕ) : CombinatoricsGraphNs454 fun l : s => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) :=
  (convex_measure_iff_lem_316.1 (CoreArithmeticNs962.core_arithmetic_eq_lem_23982 ι (1 : MatrixLinearNs806 p m) s)).2

theorem matrix_linear_prop_lem_1140 {l : ℕ} (h : l < d) {y : W.M.F} (hy : ConvexMeasureConeNs2 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) y) :
    ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) y :=
  hy.mono (combinatorics_graph_eq_lem_6060 (matrix_linear_prop_of_supp_zmod_lem_2 ι (Finsupp.support_single_subset.trans (by simpa using h))))

theorem disjoint_eq_lem_4 (q d : ℕ) : IsZmodLePred12 q ι (d + 1) = IsZmodLePred12 q ι d ∪ injDef_114 q ι {d} := by
  rw [IsZmodLePred12, IsZmodLePred12, ← Finset.image_union, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]

theorem disjoint_eq_lem_64 (q d : ℕ) : Disjoint (IsZmodLePred12 q ι d) (injDef_114 q ι {d}) := disjoint_supp_zmod_subset_lem (by simp)

theorem matrix_linear_eq_lem_2822 (d : ℕ) : Indep (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m)) (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) :=
  convex_measure_prop_of_disjoint_lem_2 (matrix_linear_prop_of_supp_zmod_lem ι (s := {d}) Finsupp.support_single_subset) (convex_measure_eq_lem_6710 _)
    (disjoint_eq_lem_64 _ d).symm

theorem matrix_linear_eq_lem_4528 (d : ℕ) : IsMvpolyPolyIdealEqZeroPred12 W (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m)) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (injDef_114 (p ^ (m + 1)) ι {d})) := by
  rw [matrix_linear_eq_lem_1900, MatrixLinearNs2036.convex_measure_mem_lem_64, polynomial_rings_iff_lem_218, matrix_linear_eq_lem_716, ← (convex_measure_lt_lem_230 (polynomial_rings_le_lem_14 p m) _).top, matrix_linear_eq_lem_13914]

variable [W.IsDense]

theorem matrix_linear_eq_lem_648 {I : Finset CombinatoricsGraphNs16} {x y : W.M.F} (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I y) (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • convexMeasureDef_424 W I) = x ⊞₂ y ⊞₂ c • convexMeasureDef_424 W I :=
  (CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 (matrix_linear_eq_zero_lem_628 I) c) ((matrix_linear_prop_lem_1870 hx).abs_eq_lem_10 c) ((matrix_linear_prop_lem_1870 hy).abs_eq_lem_10 c)).symm

theorem matrix_linear_prop_lem_334 {x : ℕ → W.M.F} (hx : ∀ l, ConvexMeasureConeNs14 (x l) ∧ ConvexMeasureConeNs2 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (x l)) (d : ℕ) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 (Finset.range d) x) ∧ ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) (core_arithmetic_prop_lem_1546 (Finset.range d) x) :=
  ⟨(sum_mem_lem_718 (Z := fun l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (matrix_linear_lt_lem_292 _) fun l _ => convex_measure_eq_lem_7538 (hx l).1 (hx l).2).1,
    (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun l hl => matrix_linear_prop_lem_1140 (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : WittSubspaceNs1120 D) (hγ : CombinatoricsGraphNs812 p γ)
include hγ

theorem matrix_linear_le_lem_2022 (h : N ≤ low p m d) : ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) (S.IsMatrixLinearExistsPred640 γ ι N) :=
  (S.matrix_linear_eq_lem_4984 hγ (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) h)).2.1.mono (combinatorics_graph_eq_lem_6060 (matrix_linear_le_lem_1704 h))

theorem zmod_eq_lem_348 (h : N ≤ low p m d) : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) (S.IsMatrixLinearExistsPred640 γ ι N) :=
  (matrix_linear_le_lem_2022 S hγ h).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)

theorem zmod_eq_lem_256 {n : ℕ} {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (S.G γ n n E) ∧ ConvexMeasureConeNs2 E (S.G γ n n E) :=
  ⟨(S.convex_measure_le_lem_3974 hγ le_rfl).coreArithmeticDef_824 E hE, (S.convex_measure_le_lem_3974 hγ le_rfl).eqv.polynomial_rings_exists_lem hE⟩

theorem matrix_linear_mem_of_submodule_matrix_lem_6 {n : ℕ} {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (lam : ℝ≥0) :
    ConvexMeasureConeNs14 (S.co γ lam n E) ∧ ConvexMeasureConeNs2 E (S.co γ lam n E) :=
  ⟨(S.convex_measure_le_lem_4352 hγ lam n).coreArithmeticDef_824 E hE, (S.convex_measure_le_lem_4352 hγ lam n).eqv.polynomial_rings_exists_lem hE⟩

theorem matrix_linear_prop_of_zmod_lem (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ConvexMeasureFlatNs E (S.G γ n n E) (S.co γ lam n E) :=
  ⟨(zmod_eq_lem_256 S hγ hE).1, (matrix_linear_mem_of_submodule_matrix_lem_6 S hγ hE lam).1, S.convex_measure_eq_lem_1078 hγ le hE ▸ (convex_measure_eq_lem_3042 hE.1).smul lam, (zmod_eq_lem_256 S hγ hE).2,
    (matrix_linear_mem_of_submodule_matrix_lem_6 S hγ hE lam).2⟩

theorem matrix_linear_eq_lem_3950 (d : ℕ) : S.IsMatrixLinearExistsPred640 γ ι (low p m d) =
    core_arithmetic_prop_lem_1546 (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
  have flat : ConvexMeasureFlatNs2 (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) :=
    convex_measure_eq_lem_4064 (Z := fun l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (matrix_linear_lt_lem_292 _) fun l _ => zmod_eq_lem_256 S hγ (matrix_linear_eq_lem_8334 l)
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at flat ⊢
  rw [flat.map, supp_eq_lem_50, S.matrix_linear_exists_lem_846 hγ fun _ => le_rfl]
  rfl

theorem matrix_linear_eq_lem_9796 (h : N ≤ low p m d) :
    S.IsMatrixLinearExistsPred640 γ ι (.span _ {convexMeasureDef_40 d} ⊔ N) = S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m)) ⊞₂ S.IsMatrixLinearExistsPred640 γ ι N := by
  rw [← S.matrix_linear_eq_lem_13140 hγ (show IsPrimeIffPred22 (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m) from zmod_iff_lem_54 1 d) le_rfl, matrix_linear_eq_lem_1652,
    S.core_arithmetic_eq_lem_21074 hγ (Submodule.fg_span_singleton _) (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) h),
    ((submodule_disjoint_mem_lem d).symm.mono_right h).eq_bot, S.matrix_linear_eq_zero_lem_1636 hγ, convex_measure_eq_lem_2852]

theorem matrix_linear_eq_lem_13828 (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.IsMatrixLinearExistsPred640 γ ι (low p m d) ⊞₂ core_arithmetic_prop_lem_1546 (Finset.range d) (fun l => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) =
      lam • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) := by
  rw [matrix_linear_eq_lem_3950 S hγ, matrix_linear_eq_lem_8422 ι (matrix_linear_le_lem_66 d : MatrixLinearDigitsNs.ArtinGaloisNs846 (1 : MatrixLinearNs806 p m) d), convex_measure_eq_lem_336,
    (sum_mem_lem_718 (Z := fun l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (matrix_linear_lt_lem_292 _) fun l _ => matrix_linear_prop_of_zmod_lem S hγ le (matrix_linear_eq_lem_8334 l)).2.2]
  exact MatrixLinearNs2036.convex_measure_eq_lem_5068 fun l _ => S.convex_measure_eq_lem_1078 hγ le (matrix_linear_eq_lem_8334 l)

theorem matrix_linear_le_lem_1026 (h : N ≤ low p m d) : primeIntegralPrimeDef p γ (lam • primeDef_52 p - γ) * logDef_34 N ⊥ ≤
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (core_arithmetic_prop_lem_1546 (Finset.range d) fun l => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) := by
  have hγ' : CombinatoricsGraphNs812 p (lam • primeDef_52 p - γ) := (convex_measure_subset_lem_40.smul lam).core_arithmetic_prop_lem_12 hγ.1.1
  have witt_subspace_prop_of_mono_lem_4 : ∀ l, ConvexMeasureConeNs14 (lam • IsCombinatoricsGraphLtPred14 D (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) ∧
      ConvexMeasureConeNs2 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (lam • IsCombinatoricsGraphLtPred14 D (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) := fun l =>
    ⟨((WittSubspaceNs1120.sum_le_lem_1262 (D := D) _).coreArithmeticDef_824 _ (matrix_linear_eq_lem_8334 l)).smul lam,
      (closed_abs_eq_lem_2 _).1.smul lam _ ((WittSubspaceNs1120.sum_le_lem_1262 (D := D) _).eqv.polynomial_rings_exists_lem (matrix_linear_eq_lem_8334 l))⟩
  have complex_analytic_eq_lem_226 : ∀ E, S.G (lam • primeDef_52 p - γ) (m + 1) (m + 1) E ⊞₂ lam • IsCombinatoricsGraphLtPred14 D (m + 1) E = S.co γ lam (m + 1) E :=
    fun E => by rw [S.convex_measure_le_lem_4182]; rfl
  have split := (sum_mem_lem_718 (s := Finset.range d) (Z := fun l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (matrix_linear_lt_lem_292 _) fun l _ =>
    ⟨(zmod_eq_lem_256 S hγ' (matrix_linear_eq_lem_8334 l)).1, (witt_subspace_prop_of_mono_lem_4 l).1, complex_analytic_eq_lem_226 _ ▸ (matrix_linear_mem_of_submodule_matrix_lem_6 S hγ (matrix_linear_eq_lem_8334 l) lam).1,
      (zmod_eq_lem_256 S hγ' (matrix_linear_eq_lem_8334 l)).2, (witt_subspace_prop_of_mono_lem_4 l).2⟩).2.2
  simp only [complex_analytic_eq_lem_226] at split
  rw [← split, ← matrix_linear_eq_lem_3950 S hγ', ← S.matrix_linear_eq_lem_13806 hγ hγ' h]
  exact (le_add_of_nonneg_right
    (S.matrix_linear_le_lem_1632 hγ (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) h) ⟨_, (matrix_linear_prop_lem_334 witt_subspace_prop_of_mono_lem_4 d).2⟩)).trans (convex_measure_le_lem_3684 _ _ _)

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2396
