module
public import Proofs.ConvexMeasure.ArtinGaloisNs748ConvexMeasureEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart47

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {n n' : B.T.toConvexMeasureNs1682.X}

private theorem convex_measure_le_lem_3976 (T : PlacedTensorLiouville.Closed2) : T.o ∈ T.C Unit :=
  T.prop_fld_1106 Unit (by simpa only [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using T.matrix_mem_lem_52 Unit)

private theorem convex_measure_eq_lem_5884 {T : PlacedTensorLiouville.Closed2} {Λ : T.Sub Unit} (h : CoreArithmeticValuesNs T Λ) (t : ℝ) : CoreArithmeticValuesNs T (T.tensorPower t Λ) := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  have ho := convex_measure_le_lem_3976 T
  have hΛ := T.prop_fld_1106 Unit hL
  have hlo : T.tensorPower (φ + |t|) T.o ≤ T.tensorPower t Λ :=
    calc T.tensorPower (φ + |t|) T.o ≤ T.tensorPower (t + φ) T.o :=
          PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith [le_abs_self t, neg_abs_le t]) ho
      _ = T.tensorPower t (T.tensorPower φ T.o) := PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ ho
      _ ≤ T.tensorPower t Λ := (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 t (T.submodule_lt_lem_10 _ _ ho) hΛ).2 h1
  have mvpoly_poly_ideal_exists_lem_42 : T.tensorPower t Λ ≤ T.tensorPower (-(φ + |t|)) T.o :=
    calc T.tensorPower t Λ ≤ T.tensorPower t (T.tensorPower (-φ) T.o) := (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 t hΛ (T.submodule_lt_lem_10 _ _ ho)).2 h2
      _ = T.tensorPower (t + -φ) T.o := (PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ ho).symm
      _ ≤ T.tensorPower (-(φ + |t|)) T.o := PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith [le_abs_self t, neg_abs_le t]) ho
  exact ⟨PlacedTensorLiouville.Closed2.tendsto_mem_lem_8 t hL, φ + |t|, hlo, mvpoly_poly_ideal_exists_lem_42⟩

private theorem convex_measure_prop_lem_1280 {T : PlacedTensorLiouville.Closed2} {Λ Λ' : T.Sub Unit} (h : CoreArithmeticValuesNs T Λ) (h' : CoreArithmeticValuesNs T Λ') :
    CoreArithmeticValuesNs T (Λ ⊓ Λ') := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  obtain ⟨hL', φ', h_eq_hyp_8490, -⟩ := h'
  have ho := convex_measure_le_lem_3976 T
  exact ⟨(T.L Unit).inf_mem hL hL', max φ φ',
    le_inf ((PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (le_max_left φ φ') ho).trans h1)
      ((PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (le_max_right φ φ') ho).trans h_eq_hyp_8490),
    inf_le_left.trans (h2.trans (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (neg_le_neg (le_max_left φ φ')) ho))⟩

private def wittSubspaceDef_322 {Λ : B.T.Sub Unit} (h : CoreArithmeticValuesNs B.T Λ) (w : M.F) : B.T.toConvexMeasureNs1682.X :=
  mvpoly_poly_eq_lem_4 h ((B.core_arithmetic_prop_lem_1400 Λ h).norm_iff_lem.val_fld_6074 w)

private theorem convex_measure_eq_lem_4946 {Λ : B.T.Sub Unit} (h : CoreArithmeticValuesNs B.T Λ) (w : M.F) :
    (wittSubspaceDef_322 h w).pt.1 = ((B.core_arithmetic_prop_lem_1400 Λ h).norm_iff_lem.val_fld_6074 w).pt.1 := by
  unfold wittSubspaceDef_322
  exact convex_measure_eq_lem_2320 h _

private theorem convex_measure_eq_lem_6180 {Λ : B.T.Sub Unit} (h : CoreArithmeticValuesNs B.T Λ) {w : M.F}
    (hw : (Set.range w.step).Finite) :
    IsLUB (Set.range fun β : ℝ => B.T.tensorPower (-β) (IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 (w.step β))))
      ((B.core_arithmetic_prop_lem_1400 Λ h).norm_iff_lem.val_fld_6074 w).pt.1 :=
  (B.core_arithmetic_prop_lem_1400 Λ h).norm_iff_lem.prop_fld_572 w hw

private theorem convex_measure_eq_lem_2508 {Λ : B.T.Sub Unit} (h : CoreArithmeticValuesNs B.T Λ) {w : M.F} (hw : (Set.range w.step).Finite)
    {E : ℝ} (hE : IsMvpolyPolyCardExistsPred10 h ≤ E) :
    IsLUB (Set.range fun β : ℝ => B.T.tensorPower (-β) (Λ ⊓ B.T.tensorPower (-E) (B.IsPolynomialRingsExistsPred102 (w.step β)))) (wittSubspaceDef_322 h w).pt.1 := by
  have e : ∀ β, IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 (w.step β)) = Λ ⊓ B.T.tensorPower (-E) (B.IsPolynomialRingsExistsPred102 (w.step β)) := fun β => by
    rw [← convex_measure_eq_lem_6616 h (B.prop_fld_224 _).1 hE, PlacedTensorLiouville.Closed2.matrix_mem_lem_262]
  rw [convex_measure_eq_lem_4946]
  simp only [← e]
  exact convex_measure_eq_lem_6180 h hw

private theorem convex_measure_eq_lem_6830 {Λ : B.T.Sub Unit} (h : CoreArithmeticValuesNs B.T Λ) (w : M.F) :
    B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (wittSubspaceDef_322 h w).pt.1 = B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 Λ + w.integrable_integral_eq_of_tendsto_lem := by
  have h1 : (B.T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682.convex_measure_eq_lem_7024 ((B.core_arithmetic_prop_lem_1400 Λ h).norm_iff_lem.val_fld_6074 w).pt.1 = w.integrable_integral_eq_of_tendsto_lem :=
    (B.core_arithmetic_prop_lem_1400 Λ h).norm_iff_lem.convex_measure_eq_lem_324 w
  rw [card_eq_lem_20 h ((B.core_arithmetic_prop_lem_1400 Λ h).norm_iff_lem.val_fld_6074 w).pt.2] at h1
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  rw [convex_measure_eq_lem_4946]
  linarith

private theorem convex_measure_le_lem_956 {Λ₁ Λ₂ : B.T.Sub Unit} (h₁ : CoreArithmeticValuesNs B.T Λ₁) (h₂ : CoreArithmeticValuesNs B.T Λ₂) (hle : Λ₁ ≤ Λ₂)
    {w : M.F} (hw : (Set.range w.step).Finite) : (wittSubspaceDef_322 h₁ w).pt.1 ≤ (wittSubspaceDef_322 h₂ w).pt.1 := by
  have l₂ := convex_measure_eq_lem_2508 h₂ hw (le_max_right (IsMvpolyPolyCardExistsPred10 h₁) (IsMvpolyPolyCardExistsPred10 h₂))
  refine (convex_measure_eq_lem_2508 h₁ hw (le_max_left (IsMvpolyPolyCardExistsPred10 h₁) (IsMvpolyPolyCardExistsPred10 h₂))).2 ?_
  rintro _ ⟨β, rfl⟩
  refine le_trans ?_ (l₂.1 ⟨β, rfl⟩)
  have hX := B.T.submodule_lt_lem_10 (-max (IsMvpolyPolyCardExistsPred10 h₁) (IsMvpolyPolyCardExistsPred10 h₂)) _ (B.prop_fld_224 (w.step β)).1.1
  exact (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 (-β) ((B.T.C Unit).inf_mem (B.T.prop_fld_1106 Unit h₁.1) hX)
    ((B.T.C Unit).inf_mem (B.T.prop_fld_1106 Unit h₂.1) hX)).2 (inf_le_inf_right _ hle)

private theorem convex_measure_eq_lem_1170 (t β E : ℝ) {Λ S : B.T.Sub Unit} (hΛ : Λ ∈ B.T.C Unit) (hS : S ∈ B.T.C Unit) :
    B.T.tensorPower t (B.T.tensorPower (-β) (Λ ⊓ B.T.tensorPower (-(E + t)) S)) = B.T.tensorPower (-β) (B.T.tensorPower t Λ ⊓ B.T.tensorPower (-E) S) := by
  have hX : Λ ⊓ B.T.tensorPower (-(E + t)) S ∈ B.T.C Unit := (B.T.C Unit).inf_mem hΛ (B.T.submodule_lt_lem_10 _ S hS)
  rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hX, show t + -β = -β + t by ring, PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hX,
    PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2640 _ hΛ (B.T.submodule_lt_lem_10 _ S hS), ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hS, show t + -(E + t) = -E by ring]

private theorem convex_measure_eq_lem_6074 {Λ : B.T.Sub Unit} (h : CoreArithmeticValuesNs B.T Λ) (t : ℝ) (ht : CoreArithmeticValuesNs B.T (B.T.tensorPower t Λ))
    {w : M.F} (hw : (Set.range w.step).Finite) : (wittSubspaceDef_322 ht w).pt.1 = B.T.tensorPower t (wittSubspaceDef_322 h w).pt.1 := by
  obtain ⟨E, hE, h_exp_le_hyp_114⟩ : ∃ E, IsMvpolyPolyCardExistsPred10 ht ≤ E ∧ IsMvpolyPolyCardExistsPred10 h ≤ E + t :=
    ⟨IsMvpolyPolyCardExistsPred10 ht + IsMvpolyPolyCardExistsPred10 h + |t|, by linarith [convex_measure_le_lem_384 h, abs_nonneg t],
      by linarith [convex_measure_le_lem_384 ht, neg_abs_le t]⟩
  have lt := convex_measure_eq_lem_2508 ht hw hE
  have l := convex_measure_eq_lem_2508 h hw h_exp_le_hyp_114
  have hΛ := B.T.prop_fld_1106 Unit h.1
  have hS : ∀ β, B.IsPolynomialRingsExistsPred102 (w.step β) ∈ B.T.C Unit := fun β => (B.prop_fld_224 _).1.1
  have hf : ∀ β, B.T.tensorPower (-β) (Λ ⊓ B.T.tensorPower (-(E + t)) (B.IsPolynomialRingsExistsPred102 (w.step β))) ∈ B.T.C Unit := fun β =>
    B.T.submodule_lt_lem_10 _ _ ((B.T.C Unit).inf_mem hΛ (B.T.submodule_lt_lem_10 _ _ (hS β)))
  have hU := B.T.prop_fld_1106 Unit (wittSubspaceDef_322 h w).pt.2
  have hU' := B.T.prop_fld_1106 Unit (wittSubspaceDef_322 ht w).pt.2
  apply le_antisymm
  · apply lt.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    rw [← convex_measure_eq_lem_1170 t β E hΛ (hS β)]
    exact (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 t (hf β) hU).2 (l.1 ⟨β, rfl⟩)
  · have h1 : (wittSubspaceDef_322 h w).pt.1 ≤ B.T.tensorPower (-t) (wittSubspaceDef_322 ht w).pt.1 := by
      apply l.2
      rintro _ ⟨β, rfl⟩
      dsimp only
      have hb := lt.1 ⟨β, rfl⟩
      dsimp only at hb
      rw [← convex_measure_eq_lem_1170 t β E hΛ (hS β)] at hb
      have e : B.T.tensorPower (-t) (B.T.tensorPower t (B.T.tensorPower (-β) (Λ ⊓ B.T.tensorPower (-(E + t)) (B.IsPolynomialRingsExistsPred102 (w.step β))))) =
          B.T.tensorPower (-β) (Λ ⊓ B.T.tensorPower (-(E + t)) (B.IsPolynomialRingsExistsPred102 (w.step β))) := by
        rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ (hf β), neg_add_cancel, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 (hf β)]
      rw [← e]
      exact (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 (-t) (B.T.submodule_lt_lem_10 _ _ (hf β)) hU').2 hb
    calc B.T.tensorPower t (wittSubspaceDef_322 h w).pt.1 ≤ B.T.tensorPower t (B.T.tensorPower (-t) (wittSubspaceDef_322 ht w).pt.1) :=
          (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 t hU (B.T.submodule_lt_lem_10 _ _ hU')).2 h1
      _ = (wittSubspaceDef_322 ht w).pt.1 := by
          rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hU', add_neg_cancel, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 hU']

private theorem convex_measure_le_lem_680 {x x' : B.T.toConvexMeasureNs1682.X} (hx : CoreArithmeticValuesNs B.T x.pt.1) (hx' : CoreArithmeticValuesNs B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) (r : ℝ) :
    Chain2.coeffAbsSumDef (wittSubspaceDef_322 hx w) (wittSubspaceDef_322 hx' w) r ≤ Chain2.coeffAbsSumDef x x' r := by
  have h_coeff_eq_hyp_48 : ∀ A : B.T.L Unit, (ConvexMeasureNs1242.shift r A).1 = B.T.tensorPower (-r) A.1 := fun A => by
    rw [B.T.prop_fld_156, neg_neg]
    rfl
  have h'' := convex_measure_eq_lem_5884 hx' (-r)
  have h0 := convex_measure_prop_lem_1280 hx h''
  have hb : ConvexMeasureNs1242.shift r (wittSubspaceDef_322 hx' w).pt = (wittSubspaceDef_322 h'' w).pt :=
    Subtype.ext (by rw [h_coeff_eq_hyp_48, convex_measure_eq_lem_6074 hx' (-r) h'' hw])
  have hca : (wittSubspaceDef_322 h0 w).pt ≤ (wittSubspaceDef_322 hx w).pt := convex_measure_le_lem_956 h0 hx inf_le_left hw
  have hcb : (wittSubspaceDef_322 h0 w).pt ≤ (wittSubspaceDef_322 h'' w).pt := convex_measure_le_lem_956 h0 h'' inf_le_right hw
  have core_arithmetic_eq_lem_15176 : ∀ A : B.T.L Unit, ConvexMeasureNs2062.val A = B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 A.1 := fun A => rfl
  unfold Chain2.coeffAbsSumDef
  rw [hb]
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ hcb).trans (le_of_eq ?_)
  simp only [ConvexMeasureNs2062.rel]
  rw [inf_eq_right.2 hca]
  simp only [core_arithmetic_eq_lem_15176, Sublattice.coe_inf, convex_measure_eq_lem_6830, h_coeff_eq_hyp_48]
  ring

private theorem convex_measure_le_lem_2162 {x x' : B.T.toConvexMeasureNs1682.X} (hx : CoreArithmeticValuesNs B.T x.pt.1) (hx' : CoreArithmeticValuesNs B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) : dist (wittSubspaceDef_322 hx w) (wittSubspaceDef_322 hx' w) ≤ dist x x' := by
  show Chain2.integrableIntegralDef _ _ ≤ Chain2.integrableIntegralDef _ _
  unfold Chain2.integrableIntegralDef
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact MeasureTheory.setIntegral_mono_on
    ((Chain2.integrable_lt_lem_8 _ _).add (Chain2.integrable_lt_lem_8 _ _))
    ((Chain2.integrable_lt_lem_8 _ _).add (Chain2.integrable_lt_lem_8 _ _)) measurableSet_Ioi
    fun r _ => add_le_add (convex_measure_le_lem_680 hx hx' hw r) (convex_measure_le_lem_680 hx' hx hw r)

theorem convex_measure_le_lem_2304 (h : CoreArithmeticValuesNs B.T n.pt.1) (h' : CoreArithmeticValuesNs B.T n'.pt.1) (hn : B.norm_iff_lem.convex_measure_eq_lem_7024 n = 0)
    (hn' : B.norm_iff_lem.convex_measure_eq_lem_7024 n' = 0) (z : M.F) : dist (convex_measure_eq_lem_4730 B n z) (convex_measure_eq_lem_4730 B n' z) ≤ dist n n' := by
  have polynomial_rings_eq_lem_148 : IsClosed {w : M.F | dist (wittSubspaceDef_322 h w) (wittSubspaceDef_322 h' w) ≤ dist n n'} :=
    isClosed_le (((mvpoly_poly_eq_lem_4 h).continuous.comp (B.core_arithmetic_prop_lem_1400 _ h).norm_iff_lem.cont_fld).dist
      ((mvpoly_poly_eq_lem_4 h').continuous.comp (B.core_arithmetic_prop_lem_1400 _ h').norm_iff_lem.cont_fld)) continuous_const
  have core_arithmetic_eq_lem_7230 := (polynomial_rings_eq_lem_148.closure_subset_iff (s := {w : M.F | (Set.range w.step).Finite})).2
    fun w hw => convex_measure_le_lem_2162 h h' hw
  rw [FilteredRingGrading.abs_eq_lem_1412.closure_eq] at core_arithmetic_eq_lem_7230
  rw [convex_measure_eq_lem_730 h, convex_measure_eq_lem_730 h']
  exact core_arithmetic_eq_lem_7230 (Set.mem_univ z.matrix_linear_eq_lem_3254)

end ArtinDedekindLSeries.ArtinGaloisNs748
