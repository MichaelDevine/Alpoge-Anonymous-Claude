module
public import Proofs.CoreArithmetic.CurveReductionAbsLt340
public import Proofs.CoreArithmetic.CurveReductionCardProdNe

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {R S : Type} [CommRing R] [CommRing S] {φ : Type}

namespace CoreArithmeticNs3828

variable (t : CoreArithmeticNs3828 s φ R) (c : CoreArithmeticStruct222 s φ) (b : CoreArithmeticNs1012 s R)

theorem core_arithmetic_eq_lem_2474 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.schemesCurvesDef_528 f).schemesCurvesDef_528 g = t.schemesCurvesDef_528 (g.comp f) := by
  cases t
  simp only [schemesCurvesDef_528, CoreArithmeticNs704.matrix_eq_lem_46, RingHom.comp_apply]

theorem core_arithmetic_eq_lem_22520 (i : φ) : (t.core_arithmetic_le_lem_12 c b i).Finite := by
  exact (Set.Finite.biUnion (Set.toFinite _) fun η _ => (t.table i η).core_arithmetic_eq_lem_13758).insert _

theorem core_arithmetic_eq_lem_1530 (f : R →+* S) (i : φ) : (t.schemesCurvesDef_528 f).core_arithmetic_le_lem_12 c (b.schemesCurvesDef_528 f) i = f '' t.core_arithmetic_le_lem_12 c b i := by
  simp only [core_arithmetic_le_lem_12, schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, CoreArithmeticNs704.core_arithmetic_exists_lem_1000, Set.image_insert_eq, Set.image_iUnion₂,
    map_pow]

theorem core_arithmetic_eq_lem_16360 [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : CoreArithmeticNs3828 s φ A, t'.schemesCurvesDef_528 A.subtype = t := by
  refine ⟨(⋃ i, ⋃ η, (t.table i η).coeffDef_2) ∪ ⋃ i, Set.range (t.scale i),
    (Set.finite_iUnion fun i => Set.finite_iUnion fun η => (t.table i η).core_arithmetic_eq_lem_13758).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  choose table' h_step_hyp_6052 using fun i η => CoreArithmeticNs704.mvpoly_poly_eq_lem_2260 (A := A) (t := t.table i η)
    fun x hx => hA (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
  refine ⟨⟨fun i j => ⟨t.scale i j, hA (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩, table'⟩, ?_⟩
  cases t
  simp only [schemesCurvesDef_528, h_step_hyp_6052, Subring.coe_subtype]

variable {t c b}

theorem ArtinGaloisNs2492.map (hb : b.ArtinGaloisNs2492) (h : t.ArtinGaloisNs2492 c b) (f : R →+* S) :
    (t.schemesCurvesDef_528 f).ArtinGaloisNs2492 c (b.schemesCurvesDef_528 f) := by
  intro i η hη
  have := (h i η hη).map (s.abs_lt_lem_340 η) (CoreArithmeticNs1012.core_arithmetic_prop_lem_1332 hb.branch _ η) f
  rw [← CoreArithmeticNs1012.core_arithmetic_eq_lem_20816] at this
  exact this

theorem ArtinGaloisNs2492.core_arithmetic_prop_lem_704 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : CoreArithmeticNs1260 f) (hb : b.ArtinGaloisNs2492)
    (h : ∀ o, (t.schemesCurvesDef_528 (f o)).ArtinGaloisNs2492 c (b.schemesCurvesDef_528 (f o))) : t.ArtinGaloisNs2492 c b := by
  intro i η hη
  refine CoreArithmeticNs704.CoreArithmeticNs294.core_arithmetic_prop_lem_704 hf (s.abs_lt_lem_340 η) (CoreArithmeticNs1012.core_arithmetic_prop_lem_1332 hb.branch _ η) fun o => ?_
  rw [← CoreArithmeticNs1012.core_arithmetic_eq_lem_20816]
  exact h o i η hη

end CoreArithmeticNs3828

namespace CoreArithmeticNs970

variable (t : CoreArithmeticNs970 s φ R) (c : CoreArithmeticNs3926 s φ)

theorem core_arithmetic_eq_lem_2474 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.schemesCurvesDef_528 f).schemesCurvesDef_528 g = t.schemesCurvesDef_528 (g.comp f) := by
  cases t
  simp only [schemesCurvesDef_528, CoreArithmeticNs1012.core_arithmetic_eq_lem_2474, CoreArithmeticNs3828.core_arithmetic_eq_lem_2474, RingHom.comp_apply]

theorem core_arithmetic_eq_lem_22520 (i : φ) : (t.core_arithmetic_le_lem_12 c i).Finite := by
  exact ((t.classes.core_arithmetic_eq_lem_22520 c.toCoreArithmeticStruct222 t.base i).union (Set.finite_range _)).union (Set.finite_range _)

theorem core_arithmetic_eq_lem_1530 (f : R →+* S) (i : φ) : (t.schemesCurvesDef_528 f).core_arithmetic_le_lem_12 c i = f '' t.core_arithmetic_le_lem_12 c i := by
  simp only [core_arithmetic_le_lem_12, Set.image_union, ← Set.range_comp]
  rw [show (t.schemesCurvesDef_528 f).classes = t.classes.schemesCurvesDef_528 f from rfl, show (t.schemesCurvesDef_528 f).base = t.base.schemesCurvesDef_528 f from rfl,
    CoreArithmeticNs3828.core_arithmetic_eq_lem_1530]
  rfl

theorem core_arithmetic_exists_lem_1304 (f : R →+* S) (i : φ) : (t.schemesCurvesDef_528 f).sumDef_10 c i = f (t.sumDef_10 c i) := by
  simp only [sumDef_10, schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, map_mul, map_pow]

theorem core_arithmetic_eq_lem_16360 [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : CoreArithmeticNs970 s φ A, t'.schemesCurvesDef_528 A.subtype = t := by
  obtain ⟨MvpolyPolyStruct30, h_le_hyp_776, hb⟩ := t.base.core_arithmetic_eq_lem_16360
  obtain ⟨MatrixLinearNs332, hZc, hc⟩ := t.classes.core_arithmetic_eq_lem_16360
  refine ⟨MvpolyPolyStruct30 ∪ MatrixLinearNs332 ∪ (⋃ i, Set.range (t.θ i)) ∪ ⋃ i, Set.range (t.M i),
    ((h_le_hyp_776.union hZc).union (Set.finite_iUnion fun i => Set.finite_range _)).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (Or.inl (Or.inl (Or.inl hx)))
  obtain ⟨c', hc'⟩ := hc A fun x hx => hA (Or.inl (Or.inl (Or.inr hx)))
  refine ⟨⟨b', c', fun i j => ⟨t.θ i j, hA (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩)))⟩,
    fun i j => ⟨t.M i j, hA (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩⟩, ?_⟩
  cases t
  simp only [schemesCurvesDef_528, hb', hc', Subring.coe_subtype]

variable {t c}

theorem ArtinGaloisNs2492.core_arithmetic_eq_lem_24712 (h : t.ArtinGaloisNs2492 c) (i : φ) : IsUnit (t.sumDef_10 c i) := by
  exact (IsUnit.of_mul_eq_one_right _ h.base.prop_fld_1530).mul ((IsUnit.of_mul_eq_one_right _ h.base.prop_fld_1588).pow _)

theorem ArtinGaloisNs2492.map (h : t.ArtinGaloisNs2492 c) (f : R →+* S) : (t.schemesCurvesDef_528 f).ArtinGaloisNs2492 c := by
  refine ⟨h.base.map f, h.classes.map h.base f, fun i => ?_, fun i a => ?_, fun i j hj hj' => ?_, fun i a => ?_⟩
  · simp only [schemesCurvesDef_528, CoreArithmeticNs3828.schemesCurvesDef_528, h.prop_fld_1154, map_one]
  · simp only [schemesCurvesDef_528, CoreArithmeticNs3828.schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, ← map_mul, ← map_pow, h.prop_fld_794]
  · simp only [schemesCurvesDef_528, CoreArithmeticNs3828.schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, ← map_pow, h.prop_fld_1216 i j hj hj']
  · have := congrArg f (h.dual i a)
    simp only [map_sum, map_mul, map_pow, apply_ite f, map_zero] at this
    simpa only [schemesCurvesDef_528, CoreArithmeticNs3828.schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, CoreArithmeticNs704.schemesCurvesDef_528, coeff_map] using this

theorem ArtinGaloisNs2492.core_arithmetic_prop_lem_704 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : CoreArithmeticNs1260 f) (h : ∀ o, (t.schemesCurvesDef_528 (f o)).ArtinGaloisNs2492 c) : t.ArtinGaloisNs2492 c := by
  have hb : t.base.ArtinGaloisNs2492 := CoreArithmeticNs1012.ArtinGaloisNs2492.core_arithmetic_prop_lem_704 hf fun o => (h o).base
  refine ⟨hb, CoreArithmeticNs3828.ArtinGaloisNs2492.core_arithmetic_prop_lem_704 hf hb fun o => (h o).classes, fun i => hf.eq fun o => ?_,
    fun i a => hf.eq fun o => ?_, fun i j hj hj' => hf.eq fun o => ?_, fun i a => hf.eq fun o => ?_⟩
  · have := (h o).prop_fld_1154 i
    simp only [schemesCurvesDef_528, CoreArithmeticNs3828.schemesCurvesDef_528] at this
    rw [this, map_one]
  · have := (h o).prop_fld_794 i a
    simp only [schemesCurvesDef_528, CoreArithmeticNs3828.schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, ← map_mul, ← map_pow] at this
    exact this
  · have := (h o).prop_fld_1216 i j hj hj'
    simp only [schemesCurvesDef_528, CoreArithmeticNs3828.schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, ← map_pow] at this
    exact this
  · have := (h o).dual i a
    simp only [schemesCurvesDef_528, CoreArithmeticNs3828.schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, CoreArithmeticNs704.schemesCurvesDef_528, coeff_map] at this
    simp only [map_sum, map_mul, map_pow, apply_ite (f o), map_zero]
    exact this

end CoreArithmeticNs970

end Arithmetic2.CurveReduction
