module
public import Proofs.CoreArithmetic.ArtinGaloisNs748CoreArithmeticValues
public import Proofs.CoreArithmetic.CoreArithmeticNs3456CoreArithmeticMem
public import Proofs.CoreArithmetic.CoreArithmeticNs3456CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart74
import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3456

open PlacedTensorLiouville ArtinDedekindLSeries.ArtinGaloisNs748 ArtinDedekindLSeries.ArtinGaloisNs748.Closed2

section HasHasseSchmidtDerivationKernel

variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

theorem convex_measure_eq_of_mono_lem_40 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ConvexMeasureNs1242.shift s a) :
    Monotone fun r : ℝ => ConvexMeasureNs1242.shift r a := by
  intro r r' hr
  show ConvexMeasureNs1242.shift r a ≤ ConvexMeasureNs1242.shift r' a
  have e : ConvexMeasureNs1242.shift r' a = ConvexMeasureNs1242.shift r (ConvexMeasureNs1242.shift (r' - r) a) := by
    rw [← ConvexMeasureNs1242.shift_add, show r + (r' - r) = r' by ring]
  rw [e]
  exact (ConvexMeasureNs1242.shift r).monotone (ha _ (sub_nonneg.2 hr))

theorem integrable_eq_lem_66 {p b c : L} {E : ℝ} (hb : ∀ s, 0 ≤ s → b ≤ ConvexMeasureNs1242.shift s b)
    (hcb : c ≤ ConvexMeasureNs1242.shift E b)
    (hi : IntegrableOn (fun r => ConvexMeasureNs2062.rel (ConvexMeasureNs1242.shift E p) (ConvexMeasureNs1242.shift r c)) (Set.Ioi 0)) :
    IntegrableOn (fun r => ConvexMeasureNs2062.rel p (ConvexMeasureNs1242.shift r b)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => ConvexMeasureNs2062.rel p (ConvexMeasureNs1242.shift r b) :=
      fun r r' hr => ConvexMeasureNs2062.convex_measure_le_lem_3936 p (convex_measure_eq_of_mono_lem_40 hb hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)]
    calc ConvexMeasureNs2062.rel p (ConvexMeasureNs1242.shift r b)
        = ConvexMeasureNs2062.rel (ConvexMeasureNs1242.shift E p) (ConvexMeasureNs1242.shift E (ConvexMeasureNs1242.shift r b)) :=
          (ConvexMeasureNs1242.convex_measure_le_lem_1800 E _ _).symm
      _ ≤ ConvexMeasureNs2062.rel (ConvexMeasureNs1242.shift E p) (ConvexMeasureNs1242.shift r c) := by
          refine ConvexMeasureNs2062.convex_measure_le_lem_3936 _ ?_
          rw [ConvexMeasureNs1242.convex_measure_eq_lem_4574]
          exact (ConvexMeasureNs1242.shift r).monotone hcb

theorem integrable_eq_lem_134 {p b c : L} {E : ℝ} (hp : ∀ s, 0 ≤ s → p ≤ ConvexMeasureNs1242.shift s p)
    (hbc : b ≤ ConvexMeasureNs1242.shift E c)
    (hi : IntegrableOn (fun r => ConvexMeasureNs2062.rel c (ConvexMeasureNs1242.shift r (ConvexMeasureNs1242.shift (-E) p))) (Set.Ioi 0)) :
    IntegrableOn (fun r => ConvexMeasureNs2062.rel b (ConvexMeasureNs1242.shift r p)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => ConvexMeasureNs2062.rel b (ConvexMeasureNs1242.shift r p) :=
      fun r r' hr => ConvexMeasureNs2062.convex_measure_le_lem_3936 b (convex_measure_eq_of_mono_lem_40 hp hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)]
    calc ConvexMeasureNs2062.rel b (ConvexMeasureNs1242.shift r p) ≤ ConvexMeasureNs2062.rel (ConvexMeasureNs1242.shift E c) (ConvexMeasureNs1242.shift r p) :=
          ConvexMeasureNs2062.convex_measure_le_lem_2076 hbc _
      _ = ConvexMeasureNs2062.rel (ConvexMeasureNs1242.shift (-E) (ConvexMeasureNs1242.shift E c)) (ConvexMeasureNs1242.shift (-E) (ConvexMeasureNs1242.shift r p)) :=
          (ConvexMeasureNs1242.convex_measure_le_lem_1800 (-E) _ _).symm
      _ = ConvexMeasureNs2062.rel c (ConvexMeasureNs1242.shift r (ConvexMeasureNs1242.shift (-E) p)) := by
          rw [ConvexMeasureNs1242.convex_measure_eq_lem_4456, ConvexMeasureNs1242.convex_measure_eq_lem_4574]

end HasHasseSchmidtDerivationKernel

variable {T : Closed2} {Λ : T.Sub Unit}

theorem convex_measure_le_lem_3976 : T.o ∈ T.C Unit := by
  have h := T.prop_fld_1106 Unit (T.matrix_mem_lem_52 Unit)
  rwa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] at h

theorem convex_measure_eq_lem_4660 (E : ℝ) (A : T.L Unit) : (T.shift E Unit A).1 = T.tensorPower (-E) A.1 := by
  rw [T.prop_fld_156 (-E) A, neg_neg]

theorem convex_measure_prop_lem_1782 (h : CoreArithmeticValuesNs T Λ) (a b : T.L Unit) :
    ConvexMeasureNs2062.rel (L := ↥((T.core_arithmetic_prop_lem_1400 Λ h).L Unit)) a b = ConvexMeasureNs2062.rel a b := by
  have e1 := ConvexMeasureNs1682.convex_measure_eq_lem_6992 (N := (T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682) (ι := Unit) a b
  have e2 := ConvexMeasureNs1682.convex_measure_eq_lem_6992 (N := T.toConvexMeasureNs1682) (ι := Unit) a b
  exact (ENNReal.ofReal_eq_ofReal_iff (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)).mp (e1.symm.trans e2)

theorem convex_measure_prop_lem_882 (h : CoreArithmeticValuesNs T Λ) (r : ℝ) (b : T.L Unit) :
    ConvexMeasureNs1242.shift (L := ↥(T.L Unit)) r b = ConvexMeasureNs1242.shift (L := ↥((T.core_arithmetic_prop_lem_1400 Λ h).L Unit)) r b :=
  (@id (ConvexMeasureNs1242.shift (L := ↥(T.L Unit)) r b = T.shift r Unit b) rfl).trans
    (@id (ConvexMeasureNs1242.shift (L := ↥((T.core_arithmetic_prop_lem_1400 Λ h).L Unit)) r b = T.shift r Unit b) rfl).symm

theorem convex_measure_prop_lem_220 (h : CoreArithmeticValuesNs T Λ) (a b : T.L Unit) (r : ℝ) :
    ConvexMeasureNs2062.rel (L := ↥(T.L Unit)) a (ConvexMeasureNs1242.shift (L := ↥(T.L Unit)) r b) =
      ConvexMeasureNs2062.rel (L := ↥((T.core_arithmetic_prop_lem_1400 Λ h).L Unit)) a (ConvexMeasureNs1242.shift (L := ↥((T.core_arithmetic_prop_lem_1400 Λ h).L Unit)) r b) :=
  (congrArg (ConvexMeasureNs2062.rel (L := ↥(T.L Unit)) a) (convex_measure_prop_lem_882 h r b)).trans
    (convex_measure_prop_lem_1782 h a (ConvexMeasureNs1242.shift (L := ↥((T.core_arithmetic_prop_lem_1400 Λ h).L Unit)) r b)).symm

theorem convex_measure_le_lem_396 (h : CoreArithmeticValuesNs T Λ) {E : ℝ} (hb : T.Bounded2 Λ E) :
    (⟨Λ.pow Unit, convex_measure_mem_lem_88 h Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨T.o.pow Unit, T.matrix_mem_lem_52 Unit⟩ := by
  show Λ.pow Unit ≤ (T.shift E Unit ⟨T.o.pow Unit, T.matrix_mem_lem_52 Unit⟩).1
  rw [convex_measure_eq_lem_4660]
  show Λ.pow Unit ≤ T.tensorPower (-E) (T.o.pow Unit)
  rw [PlacedTensorLiouville.Closed2.matrix_mem_lem_262, PlacedTensorLiouville.Closed2.matrix_mem_lem_262]
  exact hb.2

theorem convex_measure_le_lem_4342 (h : CoreArithmeticValuesNs T Λ) {E : ℝ} (hb : T.Bounded2 Λ E) :
    (⟨T.o.pow Unit, T.matrix_mem_lem_52 Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨Λ.pow Unit, convex_measure_mem_lem_88 h Unit⟩ := by
  show T.o.pow Unit ≤ (T.shift E Unit ⟨Λ.pow Unit, convex_measure_mem_lem_88 h Unit⟩).1
  rw [convex_measure_eq_lem_4660]
  show T.o.pow Unit ≤ T.tensorPower (-E) (Λ.pow Unit)
  rw [PlacedTensorLiouville.Closed2.matrix_mem_lem_262, PlacedTensorLiouville.Closed2.matrix_mem_lem_262]
  have h_step_hyp_12022 : T.o ∈ T.C Unit := convex_measure_le_lem_3976
  have h_card_le_hyp_426 : Λ ∈ T.C Unit := T.prop_fld_1106 Unit h.1
  have e : T.tensorPower (-E) (T.tensorPower E T.o) = T.o := by
    rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_12022, neg_add_cancel, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 h_step_hyp_12022]
  calc T.o = T.tensorPower (-E) (T.tensorPower E T.o) := e.symm
    _ ≤ T.tensorPower (-E) Λ := (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 (-E) (T.submodule_lt_lem_10 E _ h_step_hyp_12022) h_card_le_hyp_426).mpr hb.1

end ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3456

namespace ArtinDedekindLSeries.ArtinGaloisNs748.Closed2

open PlacedTensorLiouville ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3456

variable {T : Closed2} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

def IsMvpolyPolyCardExistsPred10 (h : CoreArithmeticValuesNs T Λ) : ℝ := max 0 h.2.choose

theorem convex_measure_le_lem_384 (h : CoreArithmeticValuesNs T Λ) : 0 ≤ IsMvpolyPolyCardExistsPred10 h := le_max_left _ _

theorem convex_measure_mem_lem_90 (h : CoreArithmeticValuesNs T Λ) : T.Bounded2 Λ (IsMvpolyPolyCardExistsPred10 h) := by
  have h_step_hyp_12022 : T.o ∈ T.C Unit := convex_measure_le_lem_3976
  obtain ⟨h1, h2⟩ := h.2.choose_spec
  exact And.intro ((PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (le_max_right 0 _) h_step_hyp_12022).trans h1)
    (h2.trans (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (neg_le_neg (le_max_right 0 _)) h_step_hyp_12022))

theorem integrable_eq_lem_64 (h : CoreArithmeticValuesNs T Λ) (x : (T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682.X) :
    IntegrableOn (fun r => ConvexMeasureNs2062.rel (⟨x.pt.1, x.pt.2⟩ : T.L Unit)
      (ConvexMeasureNs1242.shift r (ConvexMeasureNs1242.base : T.L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ConvexMeasureNs2062.rel (ConvexMeasureNs1242.base : T.L Unit)
      (ConvexMeasureNs1242.shift r (⟨x.pt.1, x.pt.2⟩ : T.L Unit))) (Set.Ioi 0) := by
  have hb := convex_measure_mem_lem_90 h
  constructor
  · refine integrable_eq_lem_66 (E := IsMvpolyPolyCardExistsPred10 h) (c := (ConvexMeasureNs1242.base : (T.core_arithmetic_prop_lem_1400 Λ h).L Unit))
      (fun s hs => ConvexMeasureNs1242.prop_fld_2278 s hs) (convex_measure_le_lem_396 h hb) ?_
    exact (Chain2.integrable_eq_lem_214 (IsMvpolyPolyCardExistsPred10 h) x).1.congr_fun (by intro r _; exact convex_measure_prop_lem_1782 h _ _) measurableSet_Ioi
  · refine integrable_eq_lem_134 (E := IsMvpolyPolyCardExistsPred10 h) (c := (ConvexMeasureNs1242.base : (T.core_arithmetic_prop_lem_1400 Λ h).L Unit))
      (fun s hs => x.chain s hs) (convex_measure_le_lem_4342 h hb) ?_
    exact (Chain2.integrable_eq_lem_214 (-IsMvpolyPolyCardExistsPred10 h) x).2.congr_fun (by intro r _; exact convex_measure_prop_lem_1782 h _ _) measurableSet_Ioi

theorem matrix_linear_eq_lem_8706 (h : CoreArithmeticValuesNs T Λ) (x : T.toConvexMeasureNs1682.X) :
    IntegrableOn (fun r => ConvexMeasureNs2062.rel (⟨x.pt.1, x.pt.2⟩ : (T.core_arithmetic_prop_lem_1400 Λ h).L Unit)
      (ConvexMeasureNs1242.shift r (ConvexMeasureNs1242.base : (T.core_arithmetic_prop_lem_1400 Λ h).L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ConvexMeasureNs2062.rel (ConvexMeasureNs1242.base : (T.core_arithmetic_prop_lem_1400 Λ h).L Unit)
      (ConvexMeasureNs1242.shift r (⟨x.pt.1, x.pt.2⟩ : (T.core_arithmetic_prop_lem_1400 Λ h).L Unit))) (Set.Ioi 0) := by
  have hb := convex_measure_mem_lem_90 h
  constructor
  · refine integrable_eq_lem_66 (E := IsMvpolyPolyCardExistsPred10 h) (c := (ConvexMeasureNs1242.base : T.L Unit))
      (fun s hs => ConvexMeasureNs1242.prop_fld_2278 s hs) (convex_measure_le_lem_4342 h hb) ?_
    exact (Chain2.integrable_eq_lem_214 (IsMvpolyPolyCardExistsPred10 h) x).1.congr_fun (by intro r _; exact (convex_measure_prop_lem_1782 h _ _).symm)
      measurableSet_Ioi
  · refine integrable_eq_lem_134 (E := IsMvpolyPolyCardExistsPred10 h) (c := (ConvexMeasureNs1242.base : T.L Unit))
      (fun s hs => x.chain s hs) (convex_measure_le_lem_396 h hb) ?_
    exact (Chain2.integrable_eq_lem_214 (-IsMvpolyPolyCardExistsPred10 h) x).2.congr_fun (by intro r _; exact (convex_measure_prop_lem_1782 h _ _).symm)
      measurableSet_Ioi

def convexMeasureDef_822 (h : CoreArithmeticValuesNs T Λ) (x : (T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682.X) : T.toConvexMeasureNs1682.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (integrable_eq_lem_64 h x).1, (integrable_eq_lem_64 h x).2⟩

def convexMeasureDef_192 (h : CoreArithmeticValuesNs T Λ) (x : T.toConvexMeasureNs1682.X) : (T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (matrix_linear_eq_lem_8706 h x).1, (matrix_linear_eq_lem_8706 h x).2⟩

theorem convex_measure_eq_lem_648 (h : CoreArithmeticValuesNs T Λ) : Isometry (convexMeasureDef_822 h) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have key : ∀ (u v : (T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682.X) (r : ℝ),
      Chain2.coeffAbsSumDef (convexMeasureDef_822 h u) (convexMeasureDef_822 h v) r = Chain2.coeffAbsSumDef u v r := fun u v r =>
    calc Chain2.coeffAbsSumDef (convexMeasureDef_822 h u) (convexMeasureDef_822 h v) r
        = ConvexMeasureNs2062.rel (L := ↥(T.L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (ConvexMeasureNs1242.shift (L := ↥(T.L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) := rfl
      _ = ConvexMeasureNs2062.rel (L := ↥((T.core_arithmetic_prop_lem_1400 Λ h).L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (ConvexMeasureNs1242.shift (L := ↥((T.core_arithmetic_prop_lem_1400 Λ h).L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) :=
          convex_measure_prop_lem_220 h _ _ r
      _ = Chain2.coeffAbsSumDef u v r := rfl
  rw [Chain2.integral_eq_lem_128, Chain2.integral_eq_lem_128]
  simp only [key]

theorem convex_measure_eq_lem_3310 (h : CoreArithmeticValuesNs T Λ) (x : (T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682.X) : (convexMeasureDef_822 h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((convexMeasureDef_822 h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

theorem convex_measure_eq_lem_5486 (h : CoreArithmeticValuesNs T Λ) (x : T.toConvexMeasureNs1682.X) : (convexMeasureDef_192 h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((convexMeasureDef_192 h x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.core_arithmetic_prop_lem_1400 Λ h).L Unit)) rfl)

theorem convex_measure_eq_lem_4954 (h : CoreArithmeticValuesNs T Λ) (x : (T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682.X) : convexMeasureDef_192 h (convexMeasureDef_822 h x) = x :=
  Chain2.ext (Subtype.ext ((convex_measure_eq_lem_5486 h (convexMeasureDef_822 h x)).trans (convex_measure_eq_lem_3310 h x)))

theorem convex_measure_eq_lem_406 (h : CoreArithmeticValuesNs T Λ) (x : T.toConvexMeasureNs1682.X) : convexMeasureDef_822 h (convexMeasureDef_192 h x) = x :=
  Chain2.ext (Subtype.ext ((convex_measure_eq_lem_3310 h (convexMeasureDef_192 h x)).trans (convex_measure_eq_lem_5486 h x)))

def mvpoly_poly_eq_lem_4 (h : CoreArithmeticValuesNs T Λ) : (T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682.X ≃ᵢ T.toConvexMeasureNs1682.X where
  toFun := convexMeasureDef_822 h
  invFun := convexMeasureDef_192 h
  left_inv := convex_measure_eq_lem_4954 h
  right_inv := convex_measure_eq_lem_406 h
  isometry_toFun := convex_measure_eq_lem_648 h

@[simp] theorem convex_measure_eq_lem_2320 (h : CoreArithmeticValuesNs T Λ) (x : (T.core_arithmetic_prop_lem_1400 Λ h).toConvexMeasureNs1682.X) : (mvpoly_poly_eq_lem_4 h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((mvpoly_poly_eq_lem_4 h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

@[simp] theorem convex_measure_eq_lem_7672 (h : CoreArithmeticValuesNs T Λ) (x : T.toConvexMeasureNs1682.X) : ((mvpoly_poly_eq_lem_4 h).symm x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id (((mvpoly_poly_eq_lem_4 h).symm x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.core_arithmetic_prop_lem_1400 Λ h).L Unit)) rfl)

theorem convex_measure_eq_lem_578 (h : CoreArithmeticValuesNs T Λ) : (mvpoly_poly_eq_lem_4 h Chain2.o).pt.1 = Λ :=
  (convex_measure_eq_lem_2320 h Chain2.o).trans (PlacedTensorLiouville.Closed2.matrix_mem_lem_262 Λ)

def IsConvexMeasureLePred106 (h : CoreArithmeticValuesNs T Λ) (S : T.Sub ι) : T.Sub ι := Λ.pow ι ⊓ T.tensorPower (-IsMvpolyPolyCardExistsPred10 h) S

theorem convex_measure_eq_lem_6616 (h : CoreArithmeticValuesNs T Λ) {S : T.Sub ι} (hS : T.ConvexMeasureNs26 S) {E : ℝ} (hE : IsMvpolyPolyCardExistsPred10 h ≤ E) :
    Λ.pow ι ⊓ T.tensorPower (-E) S = IsConvexMeasureLePred106 h S := by
  have hSC : S ∈ T.C ι := hS.1
  have h_step_hyp_12022 : T.o.pow ι ∈ T.C ι := T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι)
  have hle : Λ.pow ι ≤ T.tensorPower (-IsMvpolyPolyCardExistsPred10 h) (T.o.pow ι) := by
    rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7308 _ convex_measure_le_lem_3976]
    exact PlacedTensorLiouville.CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 (convex_measure_mem_lem_90 h).2
  have key : T.tensorPower (-E) S ⊓ T.tensorPower (-IsMvpolyPolyCardExistsPred10 h) (T.o.pow ι) = T.tensorPower (-IsMvpolyPolyCardExistsPred10 h) S := by
    have e := congrArg (T.tensorPower (-E)) (hS.2.2 (E - IsMvpolyPolyCardExistsPred10 h) (sub_nonneg.2 hE))
    rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2640 _ hSC (T.submodule_lt_lem_10 _ _ h_step_hyp_12022), ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_12022, ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hSC,
      show -E + (E - IsMvpolyPolyCardExistsPred10 h) = -IsMvpolyPolyCardExistsPred10 h by ring] at e
    exact e
  unfold IsConvexMeasureLePred106
  calc Λ.pow ι ⊓ T.tensorPower (-E) S = (Λ.pow ι ⊓ T.tensorPower (-IsMvpolyPolyCardExistsPred10 h) (T.o.pow ι)) ⊓ T.tensorPower (-E) S := by
        rw [inf_eq_left.2 hle]
    _ = Λ.pow ι ⊓ (T.tensorPower (-E) S ⊓ T.tensorPower (-IsMvpolyPolyCardExistsPred10 h) (T.o.pow ι)) := by
        rw [inf_assoc, inf_comm (T.tensorPower (-IsMvpolyPolyCardExistsPred10 h) (T.o.pow ι))]
    _ = Λ.pow ι ⊓ T.tensorPower (-IsMvpolyPolyCardExistsPred10 h) S := by rw [key]

theorem convex_measure_le_lem_434 (h : CoreArithmeticValuesNs T Λ) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (hle : S ≤ S') :
    IsConvexMeasureLePred106 h S ≤ IsConvexMeasureLePred106 h S' := by
  exact inf_le_inf_left _ ((PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ hS hS').mpr hle)

theorem convex_measure_prop_lem_1636 (h : CoreArithmeticValuesNs T Λ) {S : T.Sub ι} (hS : T.ConvexMeasureNs26 S) :
    (T.core_arithmetic_prop_lem_1400 Λ h).ConvexMeasureNs26 (IsConvexMeasureLePred106 (T := T) h S) ∧ (T.core_arithmetic_prop_lem_1400 Λ h).artinGaloisDef_56 (IsConvexMeasureLePred106 (T := T) h S) = T.artinGaloisDef_56 S := by
  exact core_arithmetic_eq_lem_7930 h (convex_measure_le_lem_384 h) (convex_measure_mem_lem_90 h) hS

theorem convex_measure_prop_lem_1478 (h : CoreArithmeticValuesNs T Λ) {S : T.Sub ι} (hS : T.ConvexMeasureNs26 S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.core_arithmetic_prop_lem_1400 Λ h).convexMeasureDef_562 (IsConvexMeasureLePred106 (T := T) h S) n = T.convexMeasureDef_562 S n - T.convexMeasureDef_562 S Λ := by
  exact core_arithmetic_eq_lem_5580 h (convex_measure_le_lem_384 h) (convex_measure_mem_lem_90 h) hS hn

theorem convex_measure_eq_lem_7498 (h : CoreArithmeticValuesNs T Λ) {κ : Type} [Fintype κ] {S : T.Sub ι} {S' : T.Sub κ} (hS : T.ConvexMeasureNs26 S)
    (hS' : T.ConvexMeasureNs26 S') : IsConvexMeasureLePred106 h (S.convex_measure_eq_lem_4092 S') = (IsConvexMeasureLePred106 h S).convex_measure_eq_lem_4092 (IsConvexMeasureLePred106 h S') := by
  unfold IsConvexMeasureLePred106
  rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2482 _ hS.1 hS'.1, PlacedTensorLiouville.CoreArithmeticNs170.Sub.matrix_eq_lem_128, PlacedTensorLiouville.CoreArithmeticNs170.Sub.matrix_linear_eq_lem_5138]

end ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
