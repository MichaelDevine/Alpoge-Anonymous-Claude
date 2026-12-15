module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart5
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEq

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {R S : Type} [CommRing R] [CommRing S] {ψ φ : Type}

namespace CoreArithmeticNs2456

variable (t : CoreArithmeticNs2456 s ψ φ R) (c : CoreArithmeticNs2900 s ψ φ)

theorem core_arithmetic_eq_lem_2474 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.schemesCurvesDef_528 f).schemesCurvesDef_528 g = t.schemesCurvesDef_528 (g.comp f) := by
  simp only [schemesCurvesDef_528, CoreArithmeticNs1012.core_arithmetic_eq_lem_2474, CoreArithmeticNs3828.core_arithmetic_eq_lem_2474, CoreArithmeticNs244.core_arithmetic_eq_lem_2474,
    RingHom.comp_apply]

theorem core_arithmetic_lt_lem_538 (f : R →+* S) (i : φ) : (t.schemesCurvesDef_528 f).small c i = f (t.small c i) := by
  unfold small
  split_ifs <;> rfl

theorem core_arithmetic_lt_lem_106 (f : R →+* S) (i : φ) : (t.schemesCurvesDef_528 f).coreArithmeticDef_1140 c i = f (t.coreArithmeticDef_1140 c i) := by
  unfold coreArithmeticDef_1140
  split_ifs <;> rfl

theorem core_arithmetic_eq_lem_22520 (i : ψ ⊕ φ) : (t.core_arithmetic_le_lem_12 c i).Finite := by
  rcases i with i | i
  · exact CoreArithmeticNs244.core_arithmetic_eq_lem_22520 _ _ _ _
  · exact ((((t.classes.core_arithmetic_eq_lem_22520 _ _ i).union ((Set.toFinite _).image _)).union (Set.finite_range _)).union
      (Set.finite_range _)).insert _

theorem core_arithmetic_eq_lem_1530 (f : R →+* S) (i : ψ ⊕ φ) : (t.schemesCurvesDef_528 f).core_arithmetic_le_lem_12 c i = f '' t.core_arithmetic_le_lem_12 c i := by
  rcases i with i | i
  · exact CoreArithmeticNs244.core_arithmetic_eq_lem_1530 _ _ _ _ f
  · simp only [core_arithmetic_le_lem_12, Set.image_insert_eq, Set.image_union, core_arithmetic_lt_lem_538]
    rw [← CoreArithmeticNs3828.core_arithmetic_eq_lem_1530, ← Set.range_comp, ← Set.range_comp, Set.image_image]
    simp only [Function.comp_def, ← CoreArithmeticNs1012.core_arithmetic_eq_lem_14606]
    rfl

theorem core_arithmetic_exists_lem_1304 (f : R →+* S) (i : ψ ⊕ φ) : (t.schemesCurvesDef_528 f).sumDef_10 c i = f (t.sumDef_10 c i) := by
  rcases i with i | i
  · rfl
  · simp only [sumDef_10, core_arithmetic_lt_lem_106, map_mul, map_pow]
    rfl

theorem core_arithmetic_eq_lem_16360 [Finite ψ] [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : CoreArithmeticNs2456 s ψ φ A, t'.schemesCurvesDef_528 A.subtype = t := by
  rcases t with ⟨b, k, P, u, v⟩
  obtain ⟨MvpolyPolyStruct30, h_le_hyp_776, hb⟩ := b.core_arithmetic_eq_lem_16360
  obtain ⟨h_eq_hyp_4790, h_lt_hyp_1880, hk⟩ := k.core_arithmetic_eq_lem_16360
  choose ZilberPinkHolds h_eq_hyp_3170 hP using fun i => (P i).core_arithmetic_eq_lem_16360
  refine ⟨MvpolyPolyStruct30 ∪ h_eq_hyp_4790 ∪ (⋃ i, ZilberPinkHolds i) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => u x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => v x.1 x.2.1 x.2.2),
    (((h_le_hyp_776.union h_lt_hyp_1880).union (Set.finite_iUnion h_eq_hyp_3170)).union (Set.finite_range _)).union (Set.finite_range _),
    fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (by simp [hx])
  obtain ⟨k', hk'⟩ := hk A fun x hx => hA (by simp [hx])
  choose P' hP' using fun i => hP i A fun x hx => hA (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hx⟩))))
  refine ⟨⟨b', k', P', fun x i j => ⟨u x i j, hA (Or.inl (Or.inr ⟨(x, i, j), rfl⟩))⟩,
    fun x i j => ⟨v x i j, hA (Or.inr ⟨(x, i, j), rfl⟩)⟩⟩, ?_⟩
  simp only [schemesCurvesDef_528, hb', hk', hP']
  rfl

variable {t c}

theorem ArtinGaloisNs2492.core_arithmetic_eq_lem_10934 (h : t.ArtinGaloisNs2492 c) (i : φ) : t.small c i * t.coreArithmeticDef_1140 c i = 1 := by
  unfold small coreArithmeticDef_1140
  split_ifs
  · exact h.base.prop_fld_1530
  · rw [mul_comm]; exact h.base.prop_fld_1530

theorem ArtinGaloisNs2492.core_arithmetic_eq_lem_24712 (h : t.ArtinGaloisNs2492 c) (i : ψ ⊕ φ) : IsUnit (t.sumDef_10 c i) := by
  rcases i with i | i
  · exact IsUnit.of_mul_eq_one t.base.U (by rw [mul_comm]; exact h.base.prop_fld_1530)
  · exact (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.core_arithmetic_eq_lem_10934 i)).mul
      ((IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.base.prop_fld_1588)).pow _)

theorem ArtinGaloisNs2492.map (h : t.ArtinGaloisNs2492 c) (f : R →+* S) : (t.schemesCurvesDef_528 f).ArtinGaloisNs2492 c where
  base := h.base.map f
  classes := h.classes.map h.base f
  pair i := (h.pair i).map f
  matrix_linear_prop_of_matrix_det_lem_18 i := by
    change f _ = f _ ^ _
    rw [h.matrix_linear_prop_of_matrix_det_lem_18, map_pow]
  prop_fld_1216 i k hk := by
    change f _ = f _ ^ _
    rw [h.prop_fld_1216 i k hk, map_pow]
  part i j k hjk := by
    rw [core_arithmetic_lt_lem_538, show (t.schemesCurvesDef_528 f).base = t.base.schemesCurvesDef_528 f from rfl, CoreArithmeticNs1012.core_arithmetic_eq_lem_25474,
      CoreArithmeticNs1012.core_arithmetic_eq_lem_25474]
    change (f _ - f _) * _ = _ * f _
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h.part i j k hjk]
  prop_fld_1516 i j k hjk := by
    rw [core_arithmetic_lt_lem_538]
    change f _ * f _ = _
    rw [← map_mul, h.prop_fld_1516 i j k hjk]

theorem ArtinGaloisNs2492.core_arithmetic_prop_lem_704 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : CoreArithmeticNs1260 f) (h : ∀ o, (t.schemesCurvesDef_528 (f o)).ArtinGaloisNs2492 c) : t.ArtinGaloisNs2492 c := by
  have hb : t.base.ArtinGaloisNs2492 := CoreArithmeticNs1012.ArtinGaloisNs2492.core_arithmetic_prop_lem_704 hf fun o => (h o).base
  refine ⟨hb, CoreArithmeticNs3828.ArtinGaloisNs2492.core_arithmetic_prop_lem_704 hf hb fun o => (h o).classes,
    fun i => CoreArithmeticNs244.ArtinGaloisNs2492.core_arithmetic_prop_lem_704 hf fun o => (h o).pair i, fun i => hf.eq fun o => ?_,
    fun i k hk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_⟩
  · have := (h o).matrix_linear_prop_of_matrix_det_lem_18 i
    rw [map_pow]
    exact this
  · have := (h o).prop_fld_1216 i k hk
    rw [map_pow]
    exact this
  · have := (h o).part i j k hjk
    rw [core_arithmetic_lt_lem_538, show (t.schemesCurvesDef_528 (f o)).base = t.base.schemesCurvesDef_528 (f o) from rfl, CoreArithmeticNs1012.core_arithmetic_eq_lem_25474,
      CoreArithmeticNs1012.core_arithmetic_eq_lem_25474] at this
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    exact this
  · have := (h o).prop_fld_1516 i j k hjk
    rw [core_arithmetic_lt_lem_538] at this
    rw [map_mul]
    exact this

end CoreArithmeticNs2456

end Arithmetic2.CurveReduction
