module
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic454Part2
public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinear1870Part2
public import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs962PolynomialRingsLe

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2396
open CoreArithmeticNs3666 MatrixLinearNs370 MatrixLinearNs2036
variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {d : ℕ} {N C C' : CoreArithmeticNs3798 p m}

theorem supp_eq_lem_50 (d : ℕ) : low p m d = prod_eq_lem_8 (1 : MatrixLinearNs806 p m) fun _ : Fin d => m + 1 := by
  rw [low, Finsupp.supported_eq_span_single, prod_eq_lem_8]
  simp only [matrix_linear_eq_lem_1652, ← Submodule.span_range_eq_iSup]
  exact congrArg _ (Set.ext fun a => ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨l, e⟩ => ⟨l, l.2, e⟩⟩)

theorem disjoint_supp_le_lem {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' := by
  exact Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem submodule_disjoint_mem_lem (d : ℕ) : Disjoint (low p m d) (.span _ {convexMeasureDef_40 d}) := by
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  simpa [convexMeasureDef_40] using (Finsupp.mem_supported' _ _).1 hx d (lt_irrefl d)

omit [Fact p.Prime] in
private theorem submodule_supp_mem_lem (d : ℕ) : low p m (d + 1) = .span _ {convexMeasureDef_40 d} ⊔ low p m d := by
  rw [low, low, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
    ← Submodule.span_insert, ← Set.image_insert_eq]
  congr 2
  ext l
  simp [le_iff_lt_or_eq, or_comm]

theorem matrix_linear_eq_lem_11876 (h : convexMeasureDef_40 d ∈ C) : C ⊓ low p m (d + 1) = .span _ {convexMeasureDef_40 d} ⊔ C ⊓ low p m d := by
  rw [submodule_supp_mem_lem, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h),
    inf_comm]

theorem matrix_linear_eq_lem_1356 (h : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) (h' : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = C ⊓ low p m d ⊔ C' ⊓ low p m d ⊔ log_eventually_lem_8 1 d := by
    conv_lhs => rw [matrix_linear_le_lem_104 h, matrix_linear_le_lem_104 h']
    rw [sup_sup_sup_comm, sup_idem]
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (matrix_linear_eq_lem_5858 d).symm.inf_eq_bot, sup_bot_eq]

theorem matrix_linear_le_lem_2002 (h : N.FG) (C : CoreArithmeticNs3798 p m) : logDef_34 N C = logDef_34 N ⊥ - logDef_34 (N ⊓ C) ⊥ := by
  have e := matrix_linear_eq_lem_1192 (N'' := ⊥) bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h)
  rw [matrix_linear_eq_lem_11864] at e
  linarith

theorem matrix_linear_eq_lem_2210 (h : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) :
    logDef_34 ⊤ C = logDef_34 (low p m d) ⊥ - logDef_34 (C ⊓ low p m d) ⊥ := by
  have le : log_eventually_lem_8 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  have top : (⊤ : CoreArithmeticNs3798 p m) = low p m d ⊔ C :=
    le_antisymm ((matrix_linear_eq_lem_5858 d).sup_eq_top.ge.trans (sup_le_sup_left le _)) le_top
  rw [top, submodule_le_lem_234, matrix_linear_le_lem_2002 (matrix_linear_le_lem_1164 d), inf_comm (low p m d)]

theorem matrix_linear_eq_lem_9798 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) :
    primeIntegralPrimeDef p γ γ + primeIntegralPrimeDef p γ (lam • primeDef_52 p - γ) = lam * primeIntegralPrimeDef_2 p γ := by
  rw [← convex_measure_eq_lem_2398 hγ.1 ((convex_measure_subset_lem_40.smul lam).core_arithmetic_prop_lem_12 hγ.1.1).1 hγ.1, primeIntegralPrimeDef, primeIntegralPrimeDef_2,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp [primeDef_52, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem matrix_linear_eq_lem_8334 (l : ℕ) : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
  exact CoreArithmeticNs962.core_arithmetic_eq_lem_2434 ι 1 l

theorem matrix_linear_lt_lem_292 (s : Finset ℕ) : CombinatoricsGraphNs454 fun l : s => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) := by
  exact (convex_measure_iff_lem_316.1 (CoreArithmeticNs962.core_arithmetic_eq_lem_23982 ι 1 s)).2

theorem matrix_linear_prop_lem_1140 {l : ℕ} (h : l < d) {y : W.M.F} (hy : ConvexMeasureConeNs2 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) y) :
    ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) y := by
  refine hy.mono (CoreArithmeticConeNs.core_arithmetic_eq_lem_3122 (matrix_linear_prop_of_supp_zmod_lem_2 ι ?_))
  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 h))

theorem disjoint_eq_lem_4 (q d : ℕ) : IsZmodLePred12 q ι (d + 1) = IsZmodLePred12 q ι d ∪ injDef_114 q ι {d} := by
  rw [IsZmodLePred12, IsZmodLePred12, injDef_114, Finset.range_add_one, Finset.image_insert, Finset.image_singleton,
    Finset.insert_eq, Finset.union_comm]

theorem disjoint_eq_lem_64 (q d : ℕ) : Disjoint (IsZmodLePred12 q ι d) (injDef_114 q ι {d}) := by
  exact disjoint_supp_zmod_subset_lem (Finset.disjoint_singleton_right.2 (by simp))

theorem matrix_linear_eq_lem_2822 (d : ℕ) : Indep (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m)) (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) := by
  exact convex_measure_prop_of_disjoint_lem_2 (matrix_linear_prop_of_supp_zmod_lem ι Finsupp.support_single_subset) (convex_measure_eq_lem_6710 _)
    (disjoint_eq_lem_64 _ d).symm

theorem matrix_linear_eq_lem_4528 (d : ℕ) : IsMvpolyPolyIdealEqZeroPred12 W (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m)) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (injDef_114 (p ^ (m + 1)) ι {d})) := by
  rw [show polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m) = artinGaloisDef_50 _ (ι d) from matrix_linear_eq_lem_716 ι d,
    ← (convex_measure_lt_lem_230 (polynomial_rings_le_lem_14 p m) (ι d)).top, matrix_linear_eq_lem_13914, injDef_114, Finset.image_singleton]

variable [W.IsDense]

theorem matrix_linear_eq_lem_648 {I : Finset CombinatoricsGraphNs16} {x y : W.M.F} (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I y)
    (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • convexMeasureDef_424 W I) = x ⊞₂ y ⊞₂ c • convexMeasureDef_424 W I := by
  exact (CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 (matrix_linear_eq_zero_lem_628 I) c) ((matrix_linear_prop_lem_1870 hx).abs_eq_lem_10 c)
    ((matrix_linear_prop_lem_1870 hy).abs_eq_lem_10 c)).symm

theorem matrix_linear_prop_lem_334 {x : ℕ → W.M.F} (hx : ∀ l, ConvexMeasureConeNs14 (x l) ∧ ConvexMeasureConeNs2 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (x l))
    (d : ℕ) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 (Finset.range d) x) ∧ ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) (core_arithmetic_prop_lem_1546 (Finset.range d) x) := by
  exact ⟨(sum_mem_lem_718 (Z := fun l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (matrix_linear_lt_lem_292 _)
    fun l _ => convex_measure_eq_lem_7538 (hx l).1 (hx l).2).1,
    (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun l hl => matrix_linear_prop_lem_1140 (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : WittSubspaceNs1120 D) (hγ : CombinatoricsGraphNs812 p γ)
include hγ

theorem matrix_linear_le_lem_2022 (h : N ≤ low p m d) : ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) (S.IsMatrixLinearExistsPred640 γ ι N) := by
  refine (S.matrix_linear_eq_lem_4984 hγ (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) h)).2.1.mono (CoreArithmeticConeNs.core_arithmetic_eq_lem_3122
    fun _ _ agree => funext fun a => matrix_linear_prop_of_supp_zmod_lem_2 ι (fun l hl => ?_) agree)
  exact Finset.mem_range.2 ((Finsupp.mem_supported _ _).1 (h a.2) hl)

theorem zmod_eq_lem_348 (h : N ≤ low p m d) : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) (S.IsMatrixLinearExistsPred640 γ ι N) := by
  exact (matrix_linear_le_lem_2022 S hγ h).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)

private theorem matrix_linear_prop_of_zmod_lem_10 {n : ℕ} {E : towerBound → ZMod (p ^ n)} (lam : ℝ≥0) :
    Cone (S.complex_analytic_eq_lem_98 n E) (S.co γ lam n E) := by
  rw [WittSubspaceNs1120.co, ← S.convex_measure_le_lem_4182]
  exact (Cone.gen (.inl ⟨_, n, (convex_measure_subset_lem_40.smul lam).core_arithmetic_prop_lem_12 hγ.1.1, le_rfl, rfl⟩)).box
    (.smul lam (.gen (.inr (.inl rfl))))

omit hγ in
private theorem matrix_linear_prop_of_zmod_lem_2 {n : ℕ} {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {x y : W.M.F}
    (hx : Cone (S.complex_analytic_eq_lem_98 n E) x) (hy : Cone (S.complex_analytic_eq_lem_98 n E) y) : ConvexMeasureFlatNs E x y :=
  have f := (S.abs_prop_lem_10 hE).2
  ⟨(f _ hx).1, (f _ hy).1, (f _ (hx.box hy)).1, (f _ hx).2, (f _ hy).2⟩

theorem zmod_eq_lem_256 {n : ℕ} {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ConvexMeasureConeNs14 (S.G γ n n E) ∧ ConvexMeasureConeNs2 E (S.G γ n n E) := by
  exact (S.abs_prop_lem_10 hE).2 _ (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩))

theorem matrix_linear_mem_of_submodule_matrix_lem_6 {n : ℕ} {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (lam : ℝ≥0) :
    ConvexMeasureConeNs14 (S.co γ lam n E) ∧ ConvexMeasureConeNs2 E (S.co γ lam n E) := by
  exact (S.abs_prop_lem_10 hE).2 _ (matrix_linear_prop_of_zmod_lem_10 S hγ lam)

theorem matrix_linear_prop_of_zmod_lem (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ConvexMeasureFlatNs E (S.G γ n n E) (S.co γ lam n E) := by
  exact matrix_linear_prop_of_zmod_lem_2 S hE (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩)) (matrix_linear_prop_of_zmod_lem_10 S hγ lam)

theorem matrix_linear_eq_lem_3950 (d : ℕ) : S.IsMatrixLinearExistsPred640 γ ι (low p m d) =
    core_arithmetic_prop_lem_1546 (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
  have flat : ConvexMeasureFlatNs2 (Finset.univ.map (Fin.valEmbedding (n := d)))
      fun l => S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) :=
    convex_measure_eq_lem_4064 (matrix_linear_lt_lem_292 _) fun l _ => zmod_eq_lem_256 S hγ (matrix_linear_eq_lem_8334 l)
  rw [supp_eq_lem_50, S.matrix_linear_exists_lem_846 hγ fun _ => le_rfl, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    flat.map]
  rfl

theorem matrix_linear_eq_lem_9796 (h : N ≤ low p m d) :
    S.IsMatrixLinearExistsPred640 γ ι (.span _ {convexMeasureDef_40 d} ⊔ N) = S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m)) ⊞₂ S.IsMatrixLinearExistsPred640 γ ι N := by
  have mod := S.core_arithmetic_eq_lem_21074 (ι := ι) hγ (Submodule.fg_span_singleton (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m))
    (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) h)
  rw [((submodule_disjoint_mem_lem d).symm.mono_right h).eq_bot, S.matrix_linear_eq_zero_lem_1636 hγ, convex_measure_eq_lem_2852, ← matrix_linear_eq_lem_1652,
    S.matrix_linear_eq_lem_13140 hγ (a := (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m)) (zmod_iff_lem_54 1 d) le_rfl, matrix_linear_eq_lem_1652] at mod
  exact mod.symm

theorem matrix_linear_eq_lem_13828 (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.IsMatrixLinearExistsPred640 γ ι (low p m d) ⊞₂
        core_arithmetic_prop_lem_1546 (Finset.range d) (fun l => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) =
      lam • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) := by
  rw [matrix_linear_eq_lem_3950 S hγ, (sum_mem_lem_718 (matrix_linear_lt_lem_292 _) fun l _ => matrix_linear_prop_of_zmod_lem S hγ le (matrix_linear_eq_lem_8334 l)).2.2,
    matrix_linear_eq_lem_8422 ι (matrix_linear_le_lem_66 d), convex_measure_eq_lem_336]
  exact MatrixLinearNs2036.convex_measure_eq_lem_5068 fun l _ => S.convex_measure_eq_lem_1078 hγ le (matrix_linear_eq_lem_8334 l)

theorem matrix_linear_le_lem_1026 (h : N ≤ low p m d) : primeIntegralPrimeDef p γ (lam • primeDef_52 p - γ) * logDef_34 N ⊥ ≤
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (core_arithmetic_prop_lem_1546 (Finset.range d) fun l => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) := by
  have co : CombinatoricsGraphNs812 p (lam • primeDef_52 p - γ) := (convex_measure_subset_lem_40.smul lam).core_arithmetic_prop_lem_12 hγ.1.1
  have h_eq_hyp_6636 := fun l (_ : l ∈ Finset.range d) => matrix_linear_prop_of_zmod_lem_2 S (matrix_linear_eq_lem_8334 (ι := ι) (m := m) l)
    (.gen (.inl ⟨_, _, co, le_rfl, rfl⟩)) (.smul lam (.gen (.inr (.inl rfl))))
  simp only [WittSubspaceNs1120.co, ← S.convex_measure_le_lem_4182]
  rw [← (sum_mem_lem_718 (matrix_linear_lt_lem_292 _) h_eq_hyp_6636).2.2, ← matrix_linear_eq_lem_3950 S co]
  refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
  rw [S.matrix_linear_eq_lem_13806 hγ co h]
  linarith [S.matrix_linear_le_lem_1632 (ι := ι) hγ (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) h)
    ⟨_, (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun l hl => matrix_linear_prop_lem_1140 (Finset.mem_range.1 hl) (h_eq_hyp_6636 l hl).fix'⟩]

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2396
