import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart12

noncomputable section

namespace Arithmetic2.LevelSeven.ExplicitInequalities

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304
open Classical MvPolynomial IntermediateField NumberField Height Module

namespace SchemesCurvesNs32

theorem schemes_curves_eq_lem_3562 (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (x : L)
    (hx : IsAlgebraic K x) : ∃ c : K, algebraMap K L c = x := by
  have hi : IsIntegral K x := hx.isIntegral
  have hd : (minpoly K x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  have hn : (minpoly K x).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp hn
  exact ⟨c, hc⟩

theorem schemes_curves_prop_lem_118 (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F]
    [Algebra F L] [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L] (hF : MatrixLinearNs232 K F) :
    MatrixLinearNs232 K L := by
  refine ⟨?_, fun x hx => schemes_curves_eq_lem_3562 K L x hx⟩
  obtain ⟨⟨t, matrix_linear_mem_lem_1702, hfin⟩, -⟩ := hF
  set φ : F →ₐ[K] L := IsScalarTower.toAlgHom K F L with hφ
  have hinj : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  refine ⟨algebraMap F L t, (transcendental_algebraMap_iff hinj).mpr matrix_linear_mem_lem_1702, ?_⟩
  have mvpoly_poly_coeff_eq_lem_106 : IntermediateField.map φ K⟮t⟯ = K⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hmem : ∀ y : K⟮t⟯, φ (y : F) ∈ K⟮algebraMap F L t⟯ := by
    intro y
    rw [← mvpoly_poly_coeff_eq_lem_106]
    exact (IntermediateField.mem_map _).mpr ⟨y, y.2, rfl⟩
  let e : K⟮t⟯ →+* K⟮algebraMap F L t⟯ :=
    { toFun := fun y => ⟨φ (y : F), hmem y⟩
      map_one' := by ext; simp
      map_mul' := fun y z => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun y z => by ext; simp }
  let _ : Algebra K⟮t⟯ K⟮algebraMap F L t⟯ := e.toAlgebra
  have _ : IsScalarTower K⟮t⟯ K⟮algebraMap F L t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Module.Finite K⟮t⟯ L := Module.Finite.trans F L
  exact Module.Finite.of_restrictScalars_finite K⟮t⟯ K⟮algebraMap F L t⟯ L

theorem SchemesCurvesStruct158 (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : MatrixLinearNs232 K F)
    (w : Fin 4 → F) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower K F L) (a : Fin 4 → L),
      FiniteDimensional F L ∧ Algebra.adjoin F (Set.range a) = ⊤ ∧ (∀ i, a i ^ 8 = algebraMap F L (w i)) ∧
        MatrixLinearNs232 K L := by
  classical
  have hr : ∀ i, ∃ z : AlgebraicClosure F, z ^ 8 = algebraMap F (AlgebraicClosure F) (w i) :=
    fun i => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose r hr using hr
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F (Set.range r)
  have hint : ∀ x ∈ Set.range r, IsIntegral F x := fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  let a : Fin 4 → E := fun i => ⟨r i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, a, inferInstance, ?_,
    fun i => Subtype.ext (hr i), schemes_curves_prop_lem_118 K F E hF⟩
  apply Subalgebra.map_injective (f := E.val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, IntermediateField.range_val]
  have hra : (E.val ∘ a) = r := rfl
  rw [hra]
  exact (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun x hx => (hint x hx).isAlgebraic)).symm

theorem schemes_curves_eq_lem_810 {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 := by
  have h0 : v (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap K F).injective]
    exact hc
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl := core_arithmetic_eq_lem_15176.1 (algebraMap K F c)
  have ho := core_arithmetic_eq_lem_15176.2 c
  rw [← hx] at hl ho ⊢
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem schemes_curves_ne_zero_lem_190 {F : Type} [Field F] {v : Valuation F Γ} (ht : ∃ t, IsPolynomialRingsIffPred48 (v t) ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ v s < 1 := by
  obtain ⟨t, ht⟩ := ht
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    simp [IsPolynomialRingsIffPred48] at ht
  have h1 : v t ≠ 1 := by
    intro h
    rw [h] at ht
    simp [IsPolynomialRingsIffPred48] at ht
    exact ht rfl
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨t, matrix_linear_exists_lem_1318, h⟩
  · refine ⟨t⁻¹, inv_ne_zero matrix_linear_exists_lem_1318, ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

theorem schemes_curves_eq_lem_764 {K F : Type} [Field K] [Field F] [Algebra K F] (hF : MatrixLinearNs232 K F) :
    Algebra.trdeg K F = 1 := by
  obtain ⟨⟨t0, matrix_linear_mem_lem_1702, hfin⟩, -⟩ := hF
  have hind : AlgebraicIndependent K (fun _ : Unit => t0) :=
    algebraicIndependent_unique_type_iff.mpr matrix_linear_mem_lem_1702
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun _ : Unit => t0)) F := by
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact Algebra.IsAlgebraic.of_finite _ _
  have hb := hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  have := hb.cardinalMk_eq_trdeg
  simpa using this.symm

theorem schemes_curves_le_lem_332 {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) (g : F) (hg : v g ≤ 1) (x : F)
    (hx : x ∈ Algebra.adjoin K (Set.range fun _ : Unit => g)) : v x ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨_, rfl⟩ := h
    exact hg
  | algebraMap c =>
    by_cases hc : c = 0
    · simp [hc]
    · exact (schemes_curves_eq_lem_810 core_arithmetic_eq_lem_15176 c hc).le
  | add x y _ _ hx hy => exact (v.map_add x y).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem poly_le_lem {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) (g : F) (hg : v g ≤ 1) (s : F) (hs : v s ≤ 1)
    (r : Polynomial (Algebra.adjoin K (Set.range fun _ : Unit => g))) :
    v (Polynomial.aeval s r) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (schemes_curves_le_lem_332 core_arithmetic_eq_lem_15176 g hg _ (r.coeff i).2) (pow_le_one' hs i)

theorem schemes_curves_lt_lem_110 (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : MatrixLinearNs232 K F)
    (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : Place K v) (ht : ∃ t, IsPolynomialRingsIffPred48 (v t) ≠ 0) (g : F) (hg : v g ≤ 1) :
    ∃ c : K, v (g - algebraMap K F c) < 1 := by
  classical
  by_cases hgt : Transcendental K g
  swap
  · obtain ⟨c, hc⟩ := hF.2 g (not_not.mp hgt)
    exact ⟨c, by simp [hc]⟩
  obtain ⟨s, hs0, hs⟩ := schemes_curves_ne_zero_lem_190 ht
  have hind : AlgebraicIndependent K (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hgt
  have hb : IsTranscendenceBasis K (fun _ : Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [schemes_curves_eq_lem_764 hF]; simp)
  have := hb.isAlgebraic
  obtain ⟨p, hp, hps⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin K (Set.range fun _ : Unit => g)) s
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  rw [Polynomial.X_dvd_iff] at hq
  have hqs : Polynomial.aeval s q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hps
    exact (mul_eq_zero.mp hps).resolve_left (pow_ne_zero _ hs0)
  have hsplit := Polynomial.divX_mul_X_add q
  have hc0 : ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) =
      -(Polynomial.aeval s q.divX * s) := by
    have := congrArg (Polynomial.aeval s) hsplit
    rw [hqs, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa using this
  have abs_sum_le_lem_246 : v ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) < 1 := by
    rw [hc0, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (poly_le_lem core_arithmetic_eq_lem_15176 g hg s hs.le _)) hs
  have hmem : ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) ∈
      Algebra.adjoin K {g} := by simpa [Set.range_const] using (q.coeff 0).2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨R, hR⟩ := hmem
  have hR' : Polynomial.aeval g R =
      ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) := hR
  have mvpoly_poly_submodule_exists_lem_6 := (IsAlgClosed.splits R).eq_prod_roots
  have zmodDef_48 := congrArg (fun P => v (Polynomial.aeval g P)) mvpoly_poly_submodule_exists_lem_6
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
    map_multiset_prod, Multiset.map_map] at zmodDef_48
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hlc : R.leadingCoeff ≠ 0 := by
    intro h0
    rw [Polynomial.leadingCoeff_eq_zero] at h0
    rw [h0, map_zero] at hR'
    apply hq
    ext
    simpa using hR'.symm
  have IsSumExistsPred28 : 1 ≤ v (Polynomial.aeval g R) := by
    rw [zmodDef_48, schemes_curves_eq_lem_810 core_arithmetic_eq_lem_15176 _ hlc, one_mul]
    apply Multiset.one_le_prod_map
    intro a _
    simpa using hno a
  rw [hR'] at IsSumExistsPred28
  exact absurd abs_sum_le_lem_246 (not_lt.mpr IsSumExistsPred28)

def schemesCurvesDef_46 (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem schemes_curves_eq_lem_2126 : schemesCurvesDef_46 0 = 1 := by
  rfl

theorem schemes_curves_iff_lem_192 (a b : ℤ) : schemesCurvesDef_46 a * schemesCurvesDef_46 b = schemesCurvesDef_46 (a + b) := by
  unfold schemesCurvesDef_46
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem schemes_curves_iff_lem_214 (a b : ℤ) : schemesCurvesDef_46 a ≤ schemesCurvesDef_46 b ↔ a ≤ b := by
  unfold schemesCurvesDef_46
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem schemes_curves_eq_zero_lem_136 (a : ℤ) : IsPolynomialRingsIffPred48 (schemesCurvesDef_46 a) = -a := by
  unfold IsPolynomialRingsIffPred48 schemesCurvesDef_46
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp

theorem schemes_curves_ne_zero_lem_42 (a : ℤ) : matrixLinearDef_900 (schemesCurvesDef_46 a) = 0 := by
  unfold matrixLinearDef_900 schemesCurvesDef_46
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp

theorem schemes_curves_eq_lem_2580 {F : Type} [Field F] (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (g : F)
    (hg : g ≠ 0) : v g = schemesCurvesDef_46 (-IsPolynomialRingsIffPred48 (v g)) := by
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hg)
  have h1 := core_arithmetic_eq_lem_15176 g
  rw [← hx] at h1 ⊢
  obtain ⟨r, m, rfl⟩ : ∃ (r : ℝ) (m : ℤ), x = Multiplicative.ofAdd (toLex (r, m)) :=
    ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩
  unfold matrixLinearDef_900 at h1
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at h1
  simp only [toAdd_ofAdd, ofLex_toLex] at h1
  subst h1
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp [schemesCurvesDef_46]

theorem schemes_curves_eq_lem_526 {F : Type} [Field F] (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : IsPolynomialRingsIffPred48 (v (g * h)) = IsPolynomialRingsIffPred48 (v g) + IsPolynomialRingsIffPred48 (v h) := by
  rw [map_mul]
  conv_lhs => rw [schemes_curves_eq_lem_2580 v core_arithmetic_eq_lem_15176 g hg, schemes_curves_eq_lem_2580 v core_arithmetic_eq_lem_15176 h hh]
  rw [schemes_curves_iff_lem_192, schemes_curves_eq_zero_lem_136]
  ring

theorem schemes_curves_eq_zero_lem_134 {F : Type} [Field F] (v : Valuation F Γ) : IsPolynomialRingsIffPred48 (v 1) = 0 := by
  rw [map_one, ← schemes_curves_eq_lem_2126, schemes_curves_eq_zero_lem_136, neg_zero]

theorem schemes_curves_eq_zero_lem_38 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by
  unfold IsPolynomialRingsIffPred48
  rw [dif_pos rfl]

def schemesCurvesDef_226 {F : Type} [Field F] (v : Valuation F Γ) (n : ℤ) (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
    (hn : 0 < n) (hd : ∀ g, n ∣ IsPolynomialRingsIffPred48 (v g)) : Valuation F Γ where
  toFun g := if g = 0 then 0 else schemesCurvesDef_46 (-(IsPolynomialRingsIffPred48 (v g) / n))
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero, schemes_curves_eq_zero_lem_134, Int.zero_ediv, neg_zero, schemes_curves_eq_lem_2126]
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg hg, if_neg hh, if_neg (mul_ne_zero hg hh), schemes_curves_iff_lem_192,
      schemes_curves_eq_lem_526 v core_arithmetic_eq_lem_15176 g h hg hh, Int.add_ediv_of_dvd_left (hd g), neg_add]
  map_add_le_max' g h := by
    by_cases hgh : g + h = 0
    · rw [if_pos hgh]
      exact zero_le'
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg hgh, if_neg hg, if_neg hh]
    rcases le_max_iff.mp (v.map_add g h) with h1 | h1
    · apply le_max_of_le_left
      rw [schemes_curves_eq_lem_2580 v core_arithmetic_eq_lem_15176 (g + h) hgh] at h1
      rw [schemes_curves_eq_lem_2580 v core_arithmetic_eq_lem_15176 g hg, schemes_curves_iff_lem_214] at h1
      rw [schemes_curves_iff_lem_214, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)
    · apply le_max_of_le_right
      rw [schemes_curves_eq_lem_2580 v core_arithmetic_eq_lem_15176 (g + h) hgh] at h1
      rw [schemes_curves_eq_lem_2580 v core_arithmetic_eq_lem_15176 h hh, schemes_curves_iff_lem_214] at h1
      rw [schemes_curves_iff_lem_214, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)

theorem schemes_curves_eq_zero_lem_8 {F : Type} [Field F] (v : Valuation F Γ) (n : ℤ)
    (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (hn : 0 < n) (hd : ∀ g, n ∣ IsPolynomialRingsIffPred48 (v g)) (g : F) :
    schemesCurvesDef_226 v n core_arithmetic_eq_lem_15176 hn hd g = if g = 0 then 0 else schemesCurvesDef_46 (-(IsPolynomialRingsIffPred48 (v g) / n)) := rfl

theorem schemes_curves_iff_lem_116 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : Place K v)
    (ht : ∃ t, IsPolynomialRingsIffPred48 (v t) ≠ 0) :
    ∃ v' : Valuation F Γ, Place K v' ∧ (∃ t, IsPolynomialRingsIffPred48 (v' t) = 1) ∧ ∀ g, v' g ≤ 1 ↔ v g ≤ 1 := by
  obtain ⟨t, ht⟩ := ht
  have hv1 := core_arithmetic_eq_lem_15176.1
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ g : F, g ≠ 0 ∧ IsPolynomialRingsIffPred48 (v g) = m}
      zero_mem' := ⟨1, one_ne_zero, schemes_curves_eq_zero_lem_134 v⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g * h, mul_ne_zero hg hh, schemes_curves_eq_lem_526 v hv1 g h hg hh⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, inv_ne_zero hg, ?_⟩
        have := schemes_curves_eq_lem_526 v hv1 g g⁻¹ hg (inv_ne_zero hg)
        rw [mul_inv_cancel₀ hg, schemes_curves_eq_zero_lem_134 v] at this
        omega }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have hmem : ∀ m, m ∈ H ↔ a ∣ m := fun m => by
    rw [ha, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    apply ht
    rw [map_zero, schemes_curves_eq_zero_lem_38]
  have h_step_hyp_11214 : IsPolynomialRingsIffPred48 (v t) ∈ H := ⟨t, matrix_linear_exists_lem_1318, rfl⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ht (zero_dvd_iff.mp ((hmem _).mp h_step_hyp_11214))
  have hn : 0 < |a| := abs_pos.mpr ha0
  have hd : ∀ g, |a| ∣ IsPolynomialRingsIffPred48 (v g) := by
    intro g
    by_cases hg : g = 0
    · rw [hg, map_zero, schemes_curves_eq_zero_lem_38]
      exact dvd_zero _
    · exact (abs_dvd _ _).mpr ((hmem _).mp ⟨g, hg, rfl⟩)
  have h_abs_le_hyp_90 : |a| ∈ H := by
    rcases abs_choice a with h | h <;> rw [h]
    · exact (hmem _).mpr dvd_rfl
    · exact (hmem _).mpr (dvd_neg.mpr dvd_rfl)
  obtain ⟨matrixLinearDef_936, hg0, h_ne_zero_hyp_436⟩ := h_abs_le_hyp_90
  refine ⟨schemesCurvesDef_226 v |a| hv1 hn hd, ⟨?_, ?_⟩, ⟨matrixLinearDef_936, ?_⟩, ?_⟩
  · intro g
    rw [schemes_curves_eq_zero_lem_8]
    split_ifs
    · unfold matrixLinearDef_900
      rw [dif_pos rfl]
    · exact schemes_curves_ne_zero_lem_42 _
  · intro c
    rw [schemes_curves_eq_zero_lem_8]
    split_ifs
    · exact schemes_curves_eq_zero_lem_38
    · rw [schemes_curves_eq_zero_lem_136, neg_neg, core_arithmetic_eq_lem_15176.2 c, Int.zero_ediv]
  · rw [schemes_curves_eq_zero_lem_8, if_neg hg0, schemes_curves_eq_zero_lem_136, neg_neg, h_ne_zero_hyp_436,
      Int.ediv_self (ne_of_gt hn)]
  · intro g
    rw [schemes_curves_eq_zero_lem_8]
    split_ifs with hg
    · simp [hg]
    · conv_rhs => rw [schemes_curves_eq_lem_2580 v hv1 g hg]
      rw [← schemes_curves_eq_lem_2126, schemes_curves_iff_lem_214, schemes_curves_iff_lem_214, neg_nonpos, neg_nonpos,
        Int.ediv_nonneg_iff_of_pos hn]

theorem schemes_curves_eq_lem_2444 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (D : Derivation K F F) :
    ∃ absDef_460 : Derivation K L L, ∀ g, absDef_460 (algebraMap F L g) = algebraMap F L (D g) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F L := inferInstance
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let φ : Ω[F⁄K] →ₗ[F] L := (Algebra.linearMap F L).comp D.liftKaehlerDifferential
  let ψ : Ω[L⁄K] →ₗ[L] L := (φ.liftBaseChange L).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K F L).symm.toLinearMap
  refine ⟨ψ.compDer (KaehlerDifferential.D K L), fun g => ?_⟩
  simp [ψ, φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def schemesCurvesDef_812 (K L : Type) [Field K] [Field L] [Algebra K L] (D : Derivation K L L) :
    IntermediateField K L where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := by simp
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

def schemesCurvesDef_368 (K L : Type) [Field K] [Field L] [Algebra K L] (D : Derivation K L L)
    (S : IntermediateField K L) (hS : ∀ s ∈ S, D s = 0) : Derivation S L L :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun m x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, D.leibniz,
          IntermediateField.algebraMap_apply, hS m m.2, smul_zero, add_zero, smul_eq_mul] }
    (fun a b => D.leibniz a b)

theorem schemes_curves_eq_zero_lem_30 (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
    (D : Derivation K L L) (S : IntermediateField K L) (hS : ∀ s ∈ S, D s = 0) (x : L)
    (hx : IsIntegral S x) : D x = 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  have h0 := (schemesCurvesDef_368 K L D S hS).map_aeval (minpoly S x) x
  rw [minpoly.aeval, map_zero] at h0
  have coeff_ne_zero_of_val_lem := (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval S x)
  rcases smul_eq_zero.mp h0.symm with h | h
  · exact absurd h coeff_ne_zero_of_val_lem
  · exact h

theorem schemes_curves_eq_lem_1976 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t : F)
    (ht : FiniteDimensional K⟮t⟯ F) (absDef_460 : Derivation K L L) (h_step_hyp_24056 : absDef_460 (algebraMap F L t) ≠ 0)
    (E : Derivation K L L) (x : L) :
    E x = E (algebraMap F L t) / absDef_460 (algebraMap F L t) * absDef_460 x := by
  set c := E (algebraMap F L t) / absDef_460 (algebraMap F L t)
  set D' : Derivation K L L := E - c • absDef_460 with hD'
  have h_step_hyp_8076 : ∀ y, D' y = E y - c * absDef_460 y := fun y => by
    rw [hD', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  set S := schemesCurvesDef_812 K L D'
  have hS : ∀ s ∈ S, D' s = 0 := fun s hs => hs
  have htS : t ∈ S.comap (IsScalarTower.toAlgHom K F L) := by
    show D' (algebraMap F L t) = 0
    rw [h_step_hyp_8076, div_mul_cancel₀ _ h_step_hyp_24056, sub_self]
  have hle : K⟮t⟯ ≤ S.comap (IsScalarTower.toAlgHom K F L) :=
    IntermediateField.adjoin_simple_le_iff.mpr htS
  have h_step_hyp_13734 : ∀ y : K⟮t⟯, D' (algebraMap F L y) = 0 := fun y => hle y.2
  have hF : ∀ y : F, D' (algebraMap F L y) = 0 := by
    intro y
    have hy : IsIntegral K⟮t⟯ y := IsIntegral.of_finite _ _
    have hyS := IsIntegral.map_of_comp_eq
      (((algebraMap F L).comp (algebraMap K⟮t⟯ F)).codRestrict S fun z => h_step_hyp_13734 z)
      (algebraMap F L) (by ext; rfl) hy
    exact schemes_curves_eq_zero_lem_30 K L D' S hS _ hyS
  have hxS := IsIntegral.map_of_comp_eq ((algebraMap F L).codRestrict S hF) (RingHom.id L)
    (by ext; rfl) (IsIntegral.of_finite F x)
  have := schemes_curves_eq_zero_lem_30 K L D' S hS _ hxS
  rw [h_step_hyp_8076, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem schemes_curves_eq_zero_lem_132 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t : F) (ht : FiniteDimensional K⟮t⟯ F)
    (absDef_460 : Derivation K L L) (h_step_hyp_24056 : absDef_460 (algebraMap F L t) ≠ 0) (ω : Ω[L⁄K])
    (hω : absDef_460.liftKaehlerDifferential ω = 0) : ω = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero L coeff_ne_zero_of_val_lem
  have h_log_eq_hyp_18 : φ = (φ.compDer (KaehlerDifferential.D K L) (algebraMap F L t) /
      absDef_460 (algebraMap F L t)) • absDef_460.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change φ (KaehlerDifferential.D K L x) = ((_ : L) • absDef_460.liftKaehlerDifferential)
      (KaehlerDifferential.D K L x)
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact schemes_curves_eq_lem_1976 K F L t ht absDef_460 h_step_hyp_24056 (φ.compDer (KaehlerDifferential.D K L)) x
  apply hφ
  rw [h_log_eq_hyp_18, LinearMap.smul_apply, hω, smul_zero]

theorem schemes_curves_eq_lem_136 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem schemes_curves_eq_lem_1898 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [matrixLinearDef_900]

theorem schemes_curves_iff_lem_156 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h_step_hyp_12920 : matrixLinearDef_900 γ = 0) (h_log_le_hyp_408 : matrixLinearDef_900 δ = 0) :
    γ ≤ δ ↔ IsPolynomialRingsIffPred48 δ ≤ IsPolynomialRingsIffPred48 γ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [schemes_curves_eq_lem_1898] at h_step_hyp_12920 h_log_le_hyp_408
  rw [schemes_curves_eq_lem_136, schemes_curves_eq_lem_136, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, h_step_hyp_12920, h_log_le_hyp_408]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem schemes_curves_eq_lem_1954 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, schemes_curves_eq_lem_136, schemes_curves_eq_lem_136, schemes_curves_eq_lem_136, toAdd_mul]
  have : (ofLex (Multiplicative.toAdd u + Multiplicative.toAdd v)).2 =
      (ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2 := rfl
  rw [this]
  ring

theorem schemes_curves_ne_zero_lem_138 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, schemes_curves_eq_lem_1898, schemes_curves_eq_lem_136, toAdd_one]
  exact ⟨rfl, rfl⟩

theorem abs_exists_lem_506 {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  induction n with
  | zero => rw [pow_zero, schemes_curves_ne_zero_lem_138.2]; simp
  | succ n ih =>
    rw [pow_succ, schemes_curves_eq_lem_1954 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem schemes_curves_le_lem_96 (K F : Type) [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (hw : Place K w) (g h : F) (hg : 1 < w g) : ∃ n : ℕ, w (h / g ^ n) ≤ 1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h_step_hyp_20044 : w g ≠ 0 := (w.ne_zero_iff).2 hg0
  have h_step_hyp_55950 : IsPolynomialRingsIffPred48 (w g) < 0 := by
    have h1 := (schemes_curves_iff_lem_156 h_step_hyp_20044 one_ne_zero (hw.1 g) schemes_curves_ne_zero_lem_138.1).not.mp (not_le.2 hg)
    rw [schemes_curves_ne_zero_lem_138.2] at h1
    omega
  by_cases hh : h = 0
  · exact ⟨0, by simp [hh]⟩
  refine ⟨(IsPolynomialRingsIffPred48 (w h)).natAbs, ?_⟩
  set n := (IsPolynomialRingsIffPred48 (w h)).natAbs with hn
  have hq : h / g ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hg0)
  have hsplit : IsPolynomialRingsIffPred48 (w h) = IsPolynomialRingsIffPred48 (w (h / g ^ n)) + n * IsPolynomialRingsIffPred48 (w g) := by
    conv_lhs => rw [show h = h / g ^ n * g ^ n by rw [div_mul_cancel₀ _ (pow_ne_zero _ hg0)]]
    rw [map_mul, map_pow, schemes_curves_eq_lem_1954 ((w.ne_zero_iff).2 hq) (pow_ne_zero _ h_step_hyp_20044),
      abs_exists_lem_506 h_step_hyp_20044]
  rw [← map_one w, schemes_curves_iff_lem_156 ((w.ne_zero_iff).2 hq) (by simp) (hw.1 _) (hw.1 _),
    map_one, schemes_curves_ne_zero_lem_138.2]
  have h1 : (n : ℤ) * IsPolynomialRingsIffPred48 (w g) ≤ -(n : ℤ) := by nlinarith
  have h2 : -(n : ℤ) ≤ IsPolynomialRingsIffPred48 (w h) := by
    rw [hn, Int.natCast_natAbs]
    exact neg_abs_le _
  linarith

theorem schemes_curves_le_lem_334 (K F : Type) [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (hw : Place K w) (ht : ∀ t, IsPolynomialRingsIffPred48 (w t) = 0) (g : F) : w g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  rw [← map_one w, schemes_curves_iff_lem_156 ((w.ne_zero_iff).2 hg) (by simp) (hw.1 _) (hw.1 _), ht, ht]

theorem schemes_curves_mem_lem_264 (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (V : ValuationSubring L) (hV : ∀ g, algebraMap F L g ∈ V) (y : L) : y ∈ V := by
  let _ : Algebra F V := ((algebraMap F L).codRestrict V hV).toAlgebra
  have : IsScalarTower F V L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi : IsIntegral V y := (Algebra.IsIntegral.isIntegral (R := F) y).tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hz]
  exact z.2

theorem coeff_le_lem_116 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [FiniteDimensional F L] (x : L) (w : Valuation F Γ) (hw : Place K w)
    (hx : ∀ O : ValuationSubring L, (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) (i : ℕ) :
    w ((minpoly F x).coeff i) ≤ 1 := by
  let A := w.valuationSubring
  let _ : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : IsIntegral A x := by
    by_contra hn
    have hxR : x ∉ (integralClosure A L).toSubring := fun h =>
      hn ((mem_integralClosure_iff _ _).1 h)
    obtain ⟨V, h_subset_hyp_124, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
    have hA : ∀ g, w g ≤ 1 → algebraMap F L g ∈ V := fun g hg =>
      h_subset_hyp_124 ((mem_integralClosure_iff A L).2 (isIntegral_algebraMap (x := (⟨g, hg⟩ : A))))
    by_cases core_arithmetic_eq_lem_7230 : ∀ g, algebraMap F L g ∈ V
    · exact hxV (schemes_curves_mem_lem_264 F L V core_arithmetic_eq_lem_7230 x)
    obtain ⟨matrixLinearDef_936, hg0⟩ := not_forall.1 core_arithmetic_eq_lem_7230
    refine hxV (hx V fun g => ⟨fun hgV => ?_, hA g⟩)
    by_contra h_step_hyp_46626
    obtain ⟨n, hn⟩ := schemes_curves_le_lem_96 K F w hw g matrixLinearDef_936 (not_le.1 h_step_hyp_46626)
    apply hg0
    have hg : g ≠ 0 := by
      rintro rfl
      simp at h_step_hyp_46626
    have : algebraMap F L matrixLinearDef_936 = algebraMap F L (matrixLinearDef_936 / g ^ n) * algebraMap F L g ^ n := by
      rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hg)]
    rw [this]
    exact mul_mem (hA _ hn) (pow_mem hgV n)
  have artin_galois_exists_of_submodule_matrix_lem := minpoly.isIntegrallyClosed_eq_field_fractions' F hint
  rw [artin_galois_exists_of_submodule_matrix_lem, Polynomial.coeff_map]
  exact ((minpoly A x).coeff i).2

theorem schemes_curves_eq_lem_2370 (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L]
    (hconst : ∀ g : F, (∀ w : Valuation F Γ, Place K w → w g ≤ 1) → ∃ c : K, g = algebraMap K F c) (x : L)
    (hx : ∀ w : Valuation F Γ, Place K w → (∃ t, IsPolynomialRingsIffPred48 (w t) ≠ 0) → ∀ O : ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) :
    ∃ c : K, x = algebraMap K L c := by
  have hc : ∀ i, ∃ c : K, (minpoly F x).coeff i = algebraMap K F c := fun i =>
    hconst _ fun w hw => by
      by_cases ht : ∃ t, IsPolynomialRingsIffPred48 (w t) ≠ 0
      · exact coeff_le_lem_116 K F L x w hw (hx w hw ht) i
      · exact schemes_curves_le_lem_334 K F w hw (fun t => not_not.1 (not_exists.1 ht t)) _
  have hlift : minpoly F x ∈ Polynomial.lifts (algebraMap K F) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      obtain ⟨c, hc⟩ := hc n
      exact ⟨c, hc.symm⟩
  have hxi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hxi)
  have hxK : IsIntegral K x := ⟨q, hqm, by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  exact ⟨c, hc.symm⟩

theorem schemes_curves_iff_lem_166 (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (v : Valuation F Γ) : ∃ O : ValuationSubring L, ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1 := by
  classical
  let f : v.valuationSubring →+* L := (algebraMap F L).comp v.valuationSubring.subtype
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, fun g => ⟨fun hg => ?_, fun hg => hA ⟨g, hg⟩⟩⟩
  by_contra core_arithmetic_eq_lem_15176
  push Not at core_arithmetic_eq_lem_15176
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at core_arithmetic_eq_lem_15176
  have hinv : v g⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (lt_trans zero_lt_one core_arithmetic_eq_lem_15176)).2 core_arithmetic_eq_lem_15176 |>.le
  have hu : IsUnit (f.codRestrict A.toSubring hA ⟨g⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap F L g, hg⟩ ?_
    apply Subtype.ext
    simp [f, hg0]
  obtain ⟨y, hy⟩ := (hloc.map_nonunit _ hu).exists_left_inv
  have hyg : (y : F) = g := by
    have h1 : (y : F) * g⁻¹ = 1 := by simpa using congrArg Subtype.val hy
    field_simp at h1
    exact h1
  have : v g ≤ 1 := hyg ▸ y.2
  exact absurd core_arithmetic_eq_lem_15176 (not_lt.2 this)

theorem schemes_curves_eq_lem_3352 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : IsPolynomialRingsIffPred48 γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h1 : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [matrixLinearDef_900] using hl
  have h2 : (ofLex (Multiplicative.toAdd x)).2 = 0 := by simpa [IsPolynomialRingsIffPred48] using ho
  have h3 : x = 1 := by
    have h4 : ofLex (Multiplicative.toAdd x) = (0, 0) := Prod.ext h1 h2
    have h5 : Multiplicative.toAdd x = 0 := by
      rw [← toLex_ofLex (Multiplicative.toAdd x), h4]; rfl
    simpa using congrArg Multiplicative.ofAdd h5
  simp [h3]

theorem schemes_curves_eq_lem_3068 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (core_arithmetic_eq_lem_15176 : Place K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 :=
  schemes_curves_eq_lem_3352 _ ((Valuation.ne_zero_iff v).mpr ((map_ne_zero (algebraMap K F)).mpr hc))
    (core_arithmetic_eq_lem_15176.1 _) (core_arithmetic_eq_lem_15176.2 c)

theorem schemes_curves_mem_lem_412 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] (D : Derivation K F F)
    (absDef_460 : Derivation K L L) (hDL : ∀ g, absDef_460 (algebraMap F L g) = algebraMap F L (D g))
    (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : Place K v) (hreg : ∀ g, v g ≤ 1 → v (D g) ≤ 1)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (x : L) (g : F)
    (hg : v g = 1) (hx : x ^ 8 = algebraMap F L g) : x ∈ O ∧ absDef_460 x ∈ O := by
  have hg0 : g ≠ 0 := by
    intro h
    simp [h] at hg
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hg0
    apply (algebraMap F L).injective
    simpa using hx.symm
  have h_mem_hyp_4208 : algebraMap F L g ∈ O := (hO g).2 hg.le
  have h_eq_hyp_5250 : x ∈ O := by
    rcases O.mem_or_inv_mem x with h | h
    · exact h
    · have e : x = x ^ 8 * x⁻¹ ^ 7 := by field_simp
      rw [e, hx]
      exact mul_mem h_mem_hyp_4208 (pow_mem h 7)
  refine ⟨h_eq_hyp_5250, ?_⟩
  have h_dvd_hyp_98 : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
  have h_le_hyp_7926 : v (8 : F) = 1 := by
    rw [h_dvd_hyp_98]
    exact schemes_curves_eq_lem_3068 K F v core_arithmetic_eq_lem_15176 8 (by norm_num)
  have hD : absDef_460 x = x * algebraMap F L (D g / (8 * g)) := by
    have e := absDef_460.leibniz_pow (a := x) 8
    rw [hx, hDL] at e
    rw [map_div₀, map_mul, ← hx, map_ofNat, e]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_one_sub_one]
    have h_ne_zero_hyp_942 : (8 : L) ≠ 0 := by
      rw [← map_ofNat (algebraMap K L) 8]
      exact (map_ne_zero _).mpr (by norm_num)
    field_simp
    ring
  rw [hD]
  refine mul_mem h_eq_hyp_5250 ((hO _).2 ?_)
  rw [map_div₀, map_mul, h_le_hyp_7926, hg, one_mul, div_one]
  exact hreg g hg.le

theorem schemes_curves_mem_of_abs_lem (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] (D : Derivation K F F) (absDef_460 : Derivation K L L)
    (hDL : ∀ g, absDef_460 (algebraMap F L g) = algebraMap F L (D g)) (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : Place K v)
    (hreg : ∀ g, v g ≤ 1 → v (D g) ≤ 1) (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1)
    (b : Fin 4 → L) (hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g) (z : L)
    (hz : z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    z ∈ O ∧ absDef_460 z ∈ O := by
  refine Subring.closure_induction (p := fun z _ => z ∈ O ∧ absDef_460 z ∈ O) ?_ ?_ ?_ ?_ ?_ ?_ hz
  · rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(hO g).2 hg, by rw [hDL]; exact (hO _).2 (hreg g hg)⟩
    · obtain ⟨g, hg, h_dvd_hyp_98⟩ := hb i
      exact schemes_curves_mem_lem_412 K F L D absDef_460 hDL v core_arithmetic_eq_lem_15176 hreg O hO (b i) g hg h_dvd_hyp_98
  · simp only [map_zero]
    exact ⟨zero_mem O, zero_mem O⟩
  · exact ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨add_mem hx1 hy1, by rw [map_add]; exact add_mem hx2 hy2⟩
  · rintro x - ⟨hx1, hx2⟩
    exact ⟨neg_mem hx1, by rw [map_neg]; exact neg_mem hx2⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨mul_mem hx1 hy1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx1 hy2) (mul_mem hy1 hx2)

theorem schemes_curves_eq_lem_470 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = x := ⟨_, (WithZero.coe_unzero h0).symm⟩
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg, ← hl]
  rfl

theorem schemes_curves_iff_lem_76 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem schemes_curves_eq_lem_2728 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem schemes_curves_eq_lem_2790 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (core_arithmetic_eq_lem_15176 : Place K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 := by
  have h0 : v (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff v).2 ((map_ne_zero _).2 hc)
  rw [schemes_curves_eq_lem_470 _ h0 (core_arithmetic_eq_lem_15176.1 _), core_arithmetic_eq_lem_15176.2 c, neg_zero, schemes_curves_eq_lem_2728]

theorem schemes_curves_le_lem_340 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (core_arithmetic_eq_lem_15176 : Place K v) (c : K) : v (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (schemes_curves_eq_lem_2790 K F v core_arithmetic_eq_lem_15176 c hc).le

theorem schemes_curves_le_lem_180 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (core_arithmetic_eq_lem_15176 : Place K v) (π : F) (hπ : IsPolynomialRingsIffPred48 (v π) = 1) (x : F) (hx : v x < 1) : v (x / π) ≤ 1 := by
  have nat_deg_lt_fld_2 : v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [IsPolynomialRingsIffPred48] at hπ
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 nat_deg_lt_fld_2)]
  by_cases hx0 : v x = 0
  · rw [hx0]
    exact zero_le
  rw [schemes_curves_eq_lem_470 _ hx0 (core_arithmetic_eq_lem_15176.1 x)] at hx ⊢
  rw [schemes_curves_eq_lem_470 _ nat_deg_lt_fld_2 (core_arithmetic_eq_lem_15176.1 π), hπ, schemes_curves_iff_lem_76]
  rw [schemes_curves_eq_lem_2728, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex] at hx
  simp at hx
  omega

theorem val_le_lem_256 (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g ≤ 1) :
    O.valuation (algebraMap F L g) ≤ 1 :=
  (O.valuation_le_one_iff _).2 ((hO g).2 hg)

theorem val_lt_lem_292 (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g < 1) :
    O.valuation (algebraMap F L g) < 1 := by
  by_cases hg0 : g = 0
  · simp [hg0]
  by_contra h
  rw [not_lt] at h
  have h_le_hyp_4022 : 0 < O.valuation (algebraMap F L g) := lt_of_lt_of_le zero_lt_one h
  have hinv : algebraMap F L g⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀]
    exact (inv_le_one₀ h_le_hyp_4022).2 h
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff v).2 hg0)] at h2
  exact absurd hg (not_lt.2 h2)

theorem val_eq_lem_300 (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g = 1) :
    O.valuation (algebraMap F L g) = 1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h1 := val_le_lem_256 F L v O hO g hg.le
  have h2 := val_le_lem_256 F L v O hO g⁻¹ (by rw [map_inv₀, hg, inv_one])
  rw [map_inv₀, map_inv₀] at h2
  have h_le_hyp_4022 : 0 < O.valuation (algebraMap F L g) :=
    (Valuation.pos_iff _).2 ((map_ne_zero _).2 hg0)
  exact le_antisymm h1 ((inv_le_one₀ h_le_hyp_4022).1 h2)

theorem schemes_curves_prop_lem_1690 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ)
    (core_arithmetic_eq_lem_15176 : Place K v) (π : F) (hπ : IsPolynomialRingsIffPred48 (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (S : Subring L)
    (hS : ∀ g, v g ≤ 1 → algebraMap F L g ∈ S) (b : L) (h_le_hyp_6578 : b ∈ S) (g : F) (hg : v g = 1)
    (hb : b ^ 8 = algebraMap F L g) :
    ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (b - algebraMap K L c) * s' = algebraMap F L π * z' := by
  obtain ⟨c, hc⟩ := hres g hg.le
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hg] at hc
    exact lt_irrefl _ hc
  set p : Polynomial K := Polynomial.X ^ 8 - Polynomial.C c with h_step_hyp_13888
  have h_step_hyp_18768 : p.Monic := Polynomial.monic_X_pow_sub_C c (by norm_num)
  have hp := (IsAlgClosed.splits p).eq_prod_roots_of_monic h_step_hyp_18768
  have hnd : p.roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C c (by norm_num) hc0)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : b ^ 8 - algebraMap K L c = (p.roots.map (fun r => b - algebraMap K L r)).prod := by
    have h := congrArg (Polynomial.aeval b) hp
    rw [map_multiset_prod, Multiset.map_map] at h
    simpa [h_step_hyp_13888, Function.comp_def] using h
  have matrix_linear_mem_lem_2216 : algebraMap F L (g - algebraMap K F c) = b ^ 8 - algebraMap K L c := by
    rw [map_sub, hb, ← IsScalarTower.algebraMap_apply]
  have h_step_hyp_47216 := val_lt_lem_292 F L v O hO _ hc
  have hconst : ∀ r : K, algebraMap K L r ∈ S := fun r => by
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (schemes_curves_le_lem_340 K F v core_arithmetic_eq_lem_15176 r)
  obtain ⟨abelianHeightsDef_526, hr0, h_step_hyp_55682⟩ : ∃ abelianHeightsDef_526 ∈ p.roots, O.valuation (b - algebraMap K L abelianHeightsDef_526) < 1 := by
    by_contra core_arithmetic_eq_lem_7230
    simp only [not_exists, not_and, not_lt] at core_arithmetic_eq_lem_7230
    have h1 : 1 ≤ ((p.roots.map (fun r => b - algebraMap K L r)).map O.valuation).prod := by
      apply Multiset.one_le_prod
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact core_arithmetic_eq_lem_7230 r hr
    rw [← map_multiset_prod, ← matrix_linear_eq_of_mvpoly_poly_lem_12, ← matrix_linear_mem_lem_2216] at h1
    exact absurd h_step_hyp_47216 (not_lt.2 h1)
  refine ⟨abelianHeightsDef_526, algebraMap F L ((g - algebraMap K F c) / π),
    ((p.roots.erase abelianHeightsDef_526).map (fun r => b - algebraMap K L r)).prod, ?_, ?_, ?_, ?_⟩
  · exact hS _ (schemes_curves_le_lem_180 K F v core_arithmetic_eq_lem_15176 π hπ _ hc)
  · apply Subring.multiset_prod_mem
    intro a ha
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 ha
    exact sub_mem h_le_hyp_6578 (hconst r)
  · rw [map_multiset_prod]
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have coeff_ne_zero_of_val_lem : r ≠ abelianHeightsDef_526 := ((Multiset.Nodup.mem_erase_iff hnd).1 hr).1
    have h1 : O.valuation (algebraMap K L (abelianHeightsDef_526 - r)) = 1 := by
      rw [IsScalarTower.algebraMap_apply K F L]
      exact val_eq_lem_300 F L v O hO _ (schemes_curves_eq_lem_2790 K F v core_arithmetic_eq_lem_15176 _ (sub_ne_zero.2 coeff_ne_zero_of_val_lem.symm))
    have heq : b - algebraMap K L r = (b - algebraMap K L abelianHeightsDef_526) + algebraMap K L (abelianHeightsDef_526 - r) := by
      rw [map_sub]
      ring
    rw [heq, Valuation.map_add_eq_of_lt_right _ (h1 ▸ h_step_hyp_55682), h1]
  · have nat_deg_lt_fld_2 : π ≠ 0 := by
      rintro rfl
      simp [IsPolynomialRingsIffPred48] at hπ
    rw [Multiset.prod_map_erase (f := fun r => b - algebraMap K L r) hr0, ← matrix_linear_eq_of_mvpoly_poly_lem_12, ← matrix_linear_mem_lem_2216, ← map_mul,
      mul_div_cancel₀ _ nat_deg_lt_fld_2]

theorem schemes_curves_prop_of_val_lem_6 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] (O : ValuationSubring L) (π : F) (S : Subring L)
    (hconst : ∀ r : K, algebraMap K L r ∈ S) (matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 : L)
    (h1 : ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (matrix_linear_mem_lem_1776 - algebraMap K L c) * s' = algebraMap F L π * z')
    (h2 : ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (matrix_linear_ne_zero_lem_38 - algebraMap K L c) * s' = algebraMap F L π * z') (hz2 : matrix_linear_ne_zero_lem_38 ∈ S) :
    (∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (matrix_linear_mem_lem_1776 + matrix_linear_ne_zero_lem_38 - algebraMap K L c) * s' = algebraMap F L π * z') ∧
    (∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (matrix_linear_mem_lem_1776 * matrix_linear_ne_zero_lem_38 - algebraMap K L c) * s' = algebraMap F L π * z') := by
  obtain ⟨c1, core_arithmetic_le_lem_1694, s1, hy1, hs1, hv1, e1⟩ := h1
  obtain ⟨c2, y2, s2, hy2, det_eq_lem_132, matrix_linear_eq_lem_4296, e2⟩ := h2
  have hc1 : algebraMap K L c1 ∈ S := hconst c1
  refine ⟨⟨c1 + c2, core_arithmetic_le_lem_1694 * s2 + y2 * s1, s1 * s2, add_mem (mul_mem hy1 det_eq_lem_132) (mul_mem hy2 hs1),
    mul_mem hs1 det_eq_lem_132, by rw [map_mul, hv1, matrix_linear_eq_lem_4296, one_mul], ?_⟩,
    ⟨c1 * c2, core_arithmetic_le_lem_1694 * matrix_linear_ne_zero_lem_38 * s2 + algebraMap K L c1 * y2 * s1, s1 * s2, ?_, mul_mem hs1 det_eq_lem_132,
      by rw [map_mul, hv1, matrix_linear_eq_lem_4296, one_mul], ?_⟩⟩
  · rw [map_add]
    linear_combination s2 * e1 + s1 * e2
  · exact add_mem (mul_mem (mul_mem hy1 hz2) det_eq_lem_132) (mul_mem (mul_mem hc1 hy2) hs1)
  · rw [map_mul]
    linear_combination matrix_linear_ne_zero_lem_38 * s2 * e1 + algebraMap K L c1 * s1 * e2

theorem schemes_curves_prop_of_abs_lem (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : Place K v) (π : F) (hπ : IsPolynomialRingsIffPred48 (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (b : Fin 4 → L) (hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g)
    (z : L) (hz : z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    ∃ (c : K) (z' s' : L), z' ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s' ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧
      O.valuation s' = 1 ∧ (z - algebraMap K L c) * s' = algebraMap F L π * z' := by
  have hS : ∀ g, v g ≤ 1 → algebraMap F L g ∈
      Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) :=
    fun g hg => Subring.subset_closure (Or.inl ⟨g, hg, rfl⟩)
  have hconst : ∀ r : K, algebraMap K L r ∈
      Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) := by
    intro r
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (schemes_curves_le_lem_340 K F v core_arithmetic_eq_lem_15176 r)
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    simp [IsPolynomialRingsIffPred48] at hπ
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨c, hc⟩ := hres g hg
      refine ⟨c, algebraMap F L ((g - algebraMap K F c) / π), 1,
        hS _ (schemes_curves_le_lem_180 K F v core_arithmetic_eq_lem_15176 π hπ _ hc), one_mem _, map_one _, ?_⟩
      rw [mul_one, ← map_mul, mul_div_cancel₀ _ nat_deg_lt_fld_2, map_sub, ← IsScalarTower.algebraMap_apply]
    · obtain ⟨g, hg, h_eq_hyp_462⟩ := hb i
      exact schemes_curves_prop_lem_1690 K F L v core_arithmetic_eq_lem_15176 π hπ hres O hO _ hS (b i)
        (Subring.subset_closure (Or.inr ⟨i, rfl⟩)) g hg h_eq_hyp_462
  | zero => exact ⟨0, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | one => exact ⟨1, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | add x y hx hy h1 h2 => exact (schemes_curves_prop_of_val_lem_6 K F L O π _ hconst x y h1 h2 hy).1
  | neg x hx h1 =>
    obtain ⟨c, z', s', hz', hs', hv', e⟩ := h1
    refine ⟨-c, -z', s', neg_mem hz', hs', hv', ?_⟩
    rw [map_neg]
    linear_combination -e
  | mul x y hx hy h1 h2 => exact (schemes_curves_prop_of_val_lem_6 K F L O π _ hconst x y h1 h2 hy).2

theorem schemes_curves_eq_lem_590 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hlg : matrixLinearDef_900 γ = 0) (h_log_le_hyp_408 : matrixLinearDef_900 δ = 0)
    (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 δ = 1) : γ = δ ^ IsPolynomialRingsIffPred48 γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg h_log_le_hyp_408 matrix_linear_eq_lem_1488 ⊢
  rw [← WithZero.coe_zpow, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_zpow]
  have hy : (ofLex (Multiplicative.toAdd y)).2 = -1 := by omega
  ext
  · simp [hlg, h_log_le_hyp_408]
  · simp [hy]

theorem schemes_curves_lt_lem_14 (δ : Γ) (hδ : δ ≠ 0) (hl : matrixLinearDef_900 δ = 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 δ = 1) : δ < 1 := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl matrix_linear_eq_lem_1488
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have hy : Multiplicative.toAdd y = toLex ((0 : ℝ), (-1 : ℤ)) := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simp only [ofLex_toLex]; omega
  rw [hy, Prod.Lex.lt_iff]
  right
  simp

theorem schemes_curves_prop_lem_1300 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : Place K v) (π : F) (hπ : IsPolynomialRingsIffPred48 (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (w : Fin 4 → F) (hw : ∀ i, w i ≠ 0)
    (h_dvd_hyp_98 : ∀ i, (8 : ℤ) ∣ IsPolynomialRingsIffPred48 (v (w i))) (a : Fin 4 → L) (ha : ∀ i, a i ^ 8 = algebraMap F L (w i))
    (hgen : Algebra.adjoin F (Set.range a) = ⊤) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    ∃ b : Fin 4 → L, (∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g) ∧ ∀ y ∈ O, ∃ z s : L,
      z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ O.valuation s = 1 ∧ y * s = z := by
  have hlg := core_arithmetic_eq_lem_15176.1
  have h_lt_hyp_1732 : v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [IsPolynomialRingsIffPred48] at hπ
  have nat_deg_lt_fld_2 : π ≠ 0 := fun h => h_lt_hyp_1732 (by rw [h, map_zero])
  have h_lt_hyp_1768 : v π < 1 := schemes_curves_lt_lem_14 (v π) h_lt_hyp_1732 (hlg π) hπ
  have zmodDef_48 : ∀ g : F, g ≠ 0 → v g = v π ^ IsPolynomialRingsIffPred48 (v g) := fun g hg =>
    schemes_curves_eq_lem_590 _ _ ((map_ne_zero v).2 hg) h_lt_hyp_1732 (hlg g) (hlg π) hπ
  have hp0 : algebraMap F L π ≠ 0 := (map_ne_zero _).2 nat_deg_lt_fld_2
  have h_le_hyp_2760 : ∀ i, IsPolynomialRingsIffPred48 (v (w i)) = 8 * (IsPolynomialRingsIffPred48 (v (w i)) / 8) := fun i =>
    (Int.mul_ediv_cancel' (h_dvd_hyp_98 i)).symm
  let b : Fin 4 → L := fun i => a i / algebraMap F L π ^ (IsPolynomialRingsIffPred48 (v (w i)) / 8)
  have hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g := by
    intro i
    refine ⟨w i / π ^ (8 * (IsPolynomialRingsIffPred48 (v (w i)) / 8)), ?_, ?_⟩
    · rw [map_div₀, map_zpow₀, ← h_le_hyp_2760 i, ← zmodDef_48 (w i) (hw i)]
      exact div_self ((map_ne_zero v).2 (hw i))
    · simp only [b, div_pow, ha i, map_div₀, map_zpow₀]
      rw [← zpow_natCast (_ ^ _), ← zpow_mul, mul_comm]
      norm_num
  set S : Subring L := Subring.closure
    ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) with hS
  have h_mem_hyp_3486 : ∀ x ∈ S, x ∈ O := by
    intro x hx
    have hle : S ≤ O.toSubring := by
      rw [hS, Subring.closure_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · exact (hO g).2 hg
      · obtain ⟨g, hg1, h_le_hyp_5636⟩ := hb i
        by_cases polynomial_rings_eq_lem_496 : b i = 0
        · rw [polynomial_rings_eq_lem_496]
          exact O.zero_mem
        have h1 : b i ^ 8 ∈ O := h_le_hyp_5636 ▸ (hO g).2 hg1.le
        rcases O.mem_or_inv_mem (b i) with h | h
        · exact h
        · have e : b i = b i ^ 8 * (b i)⁻¹ ^ 7 := by
            rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ polynomial_rings_eq_lem_496)]
            ring
          show b i ∈ O
          rw [e]
          exact mul_mem h1 (pow_mem h 7)
    exact hle hx
  have h_step_hyp_5392 : algebraMap F L π ∈ S := Subring.subset_closure (Or.inl ⟨π, h_lt_hyp_1768.le, rfl⟩)
  have h_step_hyp_11210 : O.valuation (algebraMap F L π) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO π).2 h_lt_hyp_1768.le)) fun h => ?_
    have hi : (algebraMap F L π)⁻¹ ∈ O :=
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
    rw [← map_inv₀, hO, map_inv₀] at hi
    have : (1 : Γ) ≤ v π := by
      calc (1 : Γ) = v π * (v π)⁻¹ := (mul_inv_cancel₀ h_lt_hyp_1732).symm
        _ ≤ v π := mul_le_of_le_one_right' hi
    exact absurd h_lt_hyp_1768 (not_lt.2 this)
  have h_mem_hyp_2236 : ∀ c : K, c ≠ 0 → O.valuation (algebraMap K L c) = 1 := by
    intro c hc
    have hc' : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
    have h1 : v (algebraMap K F c) = 1 := by rw [zmodDef_48 _ hc', core_arithmetic_eq_lem_15176.2 c, zpow_zero]
    rw [IsScalarTower.algebraMap_apply K F L]
    apply le_antisymm ((O.valuation_le_one_iff _).2 ((hO _).2 h1.le))
    have hi : (algebraMap F L (algebraMap K F c))⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hO _).2 (by rw [map_inv₀, h1, inv_one])
    rw [← O.valuation_le_one_iff, map_inv₀] at hi
    have coeff_ne_zero_of_val_lem : O.valuation (algebraMap F L (algebraMap K F c)) ≠ 0 :=
      (map_ne_zero _).2 ((map_ne_zero _).2 hc')
    calc (1 : O.ValueGroup) = O.valuation (algebraMap F L (algebraMap K F c)) *
          (O.valuation (algebraMap F L (algebraMap K F c)))⁻¹ := (mul_inv_cancel₀ coeff_ne_zero_of_val_lem).symm
      _ ≤ O.valuation (algebraMap F L (algebraMap K F c)) := mul_le_of_le_one_right' hi
  have h_step_hyp_46490 : Algebra.adjoin F (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have e : a i = algebraMap F L (π ^ (IsPolynomialRingsIffPred48 (v (w i)) / 8)) * b i := by
      simp only [b, map_zpow₀]
      rw [mul_div_cancel₀ _ (zpow_ne_zero _ hp0)]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hrep : ∀ y : L, ∃ n : ℕ, ∃ z0 ∈ S, y * algebraMap F L π ^ n = z0 := by
    intro y
    have hy : y ∈ Algebra.adjoin F (Set.range b) := h_step_hyp_46490 ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨0, x, Subring.subset_closure (Or.inr hx), by simp⟩
    | algebraMap g =>
      by_cases hg : g = 0
      · exact ⟨0, 0, S.zero_mem, by simp [hg]⟩
      refine ⟨(-IsPolynomialRingsIffPred48 (v g)).toNat, algebraMap F L (g * π ^ (-IsPolynomialRingsIffPred48 (v g)).toNat),
        Subring.subset_closure (Or.inl ⟨_, ?_, rfl⟩), by simp⟩
      have h_step_hyp_11082 := zmodDef_48 g hg
      generalize IsPolynomialRingsIffPred48 (v g) = m at h_step_hyp_11082 ⊢
      rw [map_mul, map_pow, h_step_hyp_11082, ← zpow_natCast, ← zpow_add₀ h_lt_hyp_1732]
      have hm : m + ((-m).toNat : ℤ) = ((m + ((-m).toNat : ℤ)).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
      rw [hm, zpow_natCast]
      exact pow_le_one' h_lt_hyp_1768.le _
    | add x y _ _ hx hy =>
      obtain ⟨n1, matrix_linear_mem_lem_1776, matrix_linear_eq_lem_13028, e1⟩ := hx
      obtain ⟨polynomial_rings_not_lem_24, matrix_linear_ne_zero_lem_38, hz2, e2⟩ := hy
      refine ⟨n1 + polynomial_rings_not_lem_24, matrix_linear_mem_lem_1776 * algebraMap F L π ^ polynomial_rings_not_lem_24 + matrix_linear_ne_zero_lem_38 * algebraMap F L π ^ n1,
        S.add_mem (S.mul_mem matrix_linear_eq_lem_13028 (S.pow_mem h_step_hyp_5392 _)) (S.mul_mem hz2 (S.pow_mem h_step_hyp_5392 _)), ?_⟩
      rw [← e1, ← e2]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n1, matrix_linear_mem_lem_1776, matrix_linear_eq_lem_13028, e1⟩ := hx
      obtain ⟨polynomial_rings_not_lem_24, matrix_linear_ne_zero_lem_38, hz2, e2⟩ := hy
      refine ⟨n1 + polynomial_rings_not_lem_24, matrix_linear_mem_lem_1776 * matrix_linear_ne_zero_lem_38, S.mul_mem matrix_linear_eq_lem_13028 hz2, ?_⟩
      rw [← e1, ← e2]
      ring
  have hdesc : ∀ n : ℕ, ∀ y ∈ O, ∀ z0 ∈ S, y * algebraMap F L π ^ n = z0 →
      ∃ z ∈ S, ∃ s ∈ S, O.valuation s = 1 ∧ y * s = z := by
    intro n
    induction n with
    | zero =>
      intro y _ z0 h_step_hyp_21172 e
      exact ⟨z0, h_step_hyp_21172, 1, S.one_mem, map_one _, by rw [← e]; simp⟩
    | succ n ih =>
      intro y hy z0 h_step_hyp_21172 e
      obtain ⟨c, z', s', hz', hs', hs1, hc⟩ := schemes_curves_prop_of_abs_lem K F L v core_arithmetic_eq_lem_15176 π hπ hres O hO b hb z0 h_step_hyp_21172
      have hc0 : c = 0 := by
        by_contra hc0
        have h1 := h_mem_hyp_2236 c hc0
        have e2 : algebraMap K L c * s' = z0 * s' - algebraMap F L π * z' := by
          rw [← hc]
          ring
        have hy1 : O.valuation y ≤ 1 := (O.valuation_le_one_iff _).2 hy
        have matrix_linear_eq_lem_13028 : O.valuation z' ≤ 1 := (O.valuation_le_one_iff _).2 (h_mem_hyp_3486 z' hz')
        have hA : O.valuation (z0 * s') < 1 := by
          rw [← e, map_mul, hs1, mul_one, map_mul, map_pow, pow_succ, ← mul_assoc]
          refine lt_of_le_of_lt (mul_le_mul_left (mul_le_one' hy1 (pow_le_one' h_step_hyp_11210.le _)) _) ?_
          rwa [one_mul]
        have hB : O.valuation (algebraMap F L π * z') < 1 := by
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' matrix_linear_eq_lem_13028) h_step_hyp_11210
        have hC := O.valuation.map_sub (z0 * s') (algebraMap F L π * z')
        rw [← e2, map_mul, h1, hs1, one_mul] at hC
        exact absurd (lt_of_le_of_lt hC (max_lt hA hB)) (lt_irrefl _)
      rw [hc0, map_zero, sub_zero] at hc
      have matrix_linear_eq_lem_9940 : (y * s') * algebraMap F L π ^ n = z' := by
        apply mul_left_cancel₀ hp0
        rw [← hc, ← e]
        ring
      obtain ⟨z, hz, s, hs, h_ne_zero_hyp_1010, matrix_linear_eq_lem_662⟩ := ih (y * s') (mul_mem hy (h_mem_hyp_3486 s' hs')) z' hz' matrix_linear_eq_lem_9940
      exact ⟨z, hz, s' * s, S.mul_mem hs' hs, by rw [map_mul, hs1, h_ne_zero_hyp_1010, one_mul],
        by rw [← matrix_linear_eq_lem_662]; ring⟩
  refine ⟨b, hb, fun y hy => ?_⟩
  obtain ⟨n, z0, h_step_hyp_21172, e⟩ := hrep y
  obtain ⟨z, hz, s, hs, hs1, e'⟩ := hdesc n y hy z0 h_step_hyp_21172 e
  exact ⟨z, s, hz, hs, hs1, e'⟩

theorem schemes_curves_iff_lem_118 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  unfold IsPolynomialRingsIffPred48
  simp
  rfl

theorem abs_iff_lem_188 (γ : Γ) (h : matrixLinearDef_900 γ = 0) : γ ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 γ := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [IsPolynomialRingsIffPred48]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one,
    Prod.Lex.le_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, h, lt_irrefl, true_and, false_or]
  omega


theorem schemes_curves_prop_lem_122 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (D : Derivation K F F) (absDef_460 : Derivation K L L)
    (hDL : ∀ g, absDef_460 (algebraMap F L g) = algebraMap F L (D g)) (u : Fin 4 → F) (a : Fin 4 → L)
    (hF : MatrixLinearNs232 K F) (hD : IsDerivNormExistsPred D) (hu : ∀ i, u i ≠ 0) (hu0 : u 0 = 1)
    (h_le_hyp_8720 : IsWittSubspaceExistsPred316 K u (fun _ e => 8 ∣ e)) (ha : ∀ i, a i ^ 8 = algebraMap F L (u i))
    (hgen : Algebra.adjoin F (Set.range a) = ⊤) (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : Place K v) (ht : ∃ t, IsPolynomialRingsIffPred48 (v t) ≠ 0)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    (∀ y ∈ O, absDef_460 y ∈ O) ∧ O ∈ points_2 K L := by
  obtain ⟨v', hv', ⟨π, hπ⟩, h_eq_hyp_9068⟩ := schemes_curves_iff_lem_116 K F v core_arithmetic_eq_lem_15176 ht
  have hres := schemes_curves_lt_lem_110 K F hF v' hv' ⟨π, by rw [hπ]; exact one_ne_zero⟩
  have hreg : ∀ g, v' g ≤ 1 → v' (D g) ≤ 1 := hD.reg v' hv'
  have h_eq_hyp_4800 : ∀ g, algebraMap F L g ∈ O ↔ v' g ≤ 1 := fun g => (hO g).trans (h_eq_hyp_9068 g).symm
  have hA := h_le_hyp_8720 v' hv' ⟨π, hπ⟩
  have h_dvd_hyp_98 : ∀ i, (8 : ℤ) ∣ IsPolynomialRingsIffPred48 (v' (u i)) := by
    intro i
    have hi : (8 : ℤ) ∣ IsPolynomialRingsIffPred48 (v' (u i)) - IsPolynomialRingsIffPred48 (norm_le_lem v' u) := hA i
    have h0 : (8 : ℤ) ∣ IsPolynomialRingsIffPred48 (v' (u 0)) - IsPolynomialRingsIffPred48 (norm_le_lem v' u) := hA 0
    rw [hu0, map_one, schemes_curves_iff_lem_118, zero_sub, dvd_neg] at h0
    simpa using dvd_add hi h0
  obtain ⟨b, hb, hy⟩ := schemes_curves_prop_lem_1300 K F L v' hv' π hπ hres u hu h_dvd_hyp_98 a ha hgen O h_eq_hyp_4800
  have hH := fun z hz => schemes_curves_mem_of_abs_lem K F L D absDef_460 hDL v' hv' hreg O h_eq_hyp_4800 b hb z hz
  have h_step_hyp_166 : ∀ s : L, O.valuation s = 1 → s ≠ 0 ∧ s⁻¹ ∈ O := by
    intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    refine ⟨hs0, ?_⟩
    rw [← O.valuation_le_one_iff, map_inv₀, hs, inv_one]
  have hconst : ∀ c : K, algebraMap K L c ∈ O := by
    intro c
    rw [IsScalarTower.algebraMap_apply K F L, h_eq_hyp_4800, abs_iff_lem_188 _ (hv'.1 _), hv'.2 c]
  have h_lt_hyp_1410 : O.valuation (algebraMap F L π) < 1 := by
    have hle : v' π ≤ 1 := (abs_iff_lem_188 _ (hv'.1 π)).2 (by rw [hπ]; norm_num)
    have h_step_hyp_15080 : v' π ≠ 1 := by
      intro h; rw [h, schemes_curves_iff_lem_118] at hπ; exact zero_ne_one hπ
    have nat_deg_lt_fld_2 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; simp [IsPolynomialRingsIffPred48] at hπ
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((h_eq_hyp_4800 π).2 hle)) fun h => h_step_hyp_15080 ?_
    have hinv : v' π⁻¹ ≤ 1 := by
      rw [← h_eq_hyp_4800, map_inv₀, ← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have h1 : v' π * v' π⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ nat_deg_lt_fld_2, map_one]
    refine le_antisymm hle ?_
    calc (1 : Γ) = v' π * v' π⁻¹ := h1.symm
      _ ≤ v' π * 1 := mul_le_mul_right hinv _
      _ = v' π := mul_one _
  have h_step_hyp_14118 : ∀ z ∈ Subring.closure
      ({x : L | ∃ g : F, v' g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b),
      ∃ c : K, O.valuation (z - algebraMap K L c) < 1 := by
    intro z hz
    obtain ⟨c, z', s', hz', -, hs', he⟩ := schemes_curves_prop_of_abs_lem K F L v' hv' π hπ hres O h_eq_hyp_4800 b hb z hz
    refine ⟨c, ?_⟩
    have h_mem_hyp_1706 := (hH z' hz').1
    have matrix_linear_eq_lem_4296 := congrArg O.valuation he
    rw [map_mul, map_mul, hs', mul_one] at matrix_linear_eq_lem_4296
    rw [matrix_linear_eq_lem_4296]
    calc O.valuation (algebraMap F L π) * O.valuation z'
        ≤ O.valuation (algebraMap F L π) * 1 :=
          mul_le_mul_right ((O.valuation_le_one_iff _).2 h_mem_hyp_1706) _
      _ = O.valuation (algebraMap F L π) := mul_one _
      _ < 1 := h_lt_hyp_1410
  refine ⟨fun y h_mem_hyp_2612 => ?_, hconst, fun y h_mem_hyp_2612 => ?_⟩
  · obtain ⟨z, s, hz, hs, artin_galois_eq_lem_4258, core_arithmetic_eq_lem_9086⟩ := hy y h_mem_hyp_2612
    obtain ⟨-, hDz⟩ := hH z hz
    obtain ⟨-, hDs⟩ := hH s hs
    obtain ⟨hs0, hsi⟩ := h_step_hyp_166 s artin_galois_eq_lem_4258
    have h_step_hyp_13630 : absDef_460 y = (absDef_460 z - y * absDef_460 s) * s⁻¹ := by
      rw [← core_arithmetic_eq_lem_9086, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm s,
        mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [h_step_hyp_13630]
    exact mul_mem (sub_mem hDz (mul_mem h_mem_hyp_2612 hDs)) hsi
  · obtain ⟨z, s, hz, hs, artin_galois_eq_lem_4258, core_arithmetic_eq_lem_9086⟩ := hy y h_mem_hyp_2612
    obtain ⟨submoduleDef_248, hcz⟩ := h_step_hyp_14118 z hz
    obtain ⟨cs, hcs⟩ := h_step_hyp_14118 s hs
    have h_le_hyp_9928 : cs ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero, artin_galois_eq_lem_4258] at hcs
      exact lt_irrefl _ hcs
    refine ⟨submoduleDef_248 / cs, ?_⟩
    have coeff_ne_zero_of_val_lem : algebraMap K L cs ≠ 0 := (map_ne_zero _).2 h_le_hyp_9928
    have e : algebraMap K L submoduleDef_248 / algebraMap K L cs * algebraMap K L cs = algebraMap K L submoduleDef_248 :=
      div_mul_cancel₀ _ coeff_ne_zero_of_val_lem
    have h_eq_hyp_322 : (y - algebraMap K L (submoduleDef_248 / cs)) * s =
        (z - algebraMap K L submoduleDef_248) - algebraMap K L (submoduleDef_248 / cs) * (s - algebraMap K L cs) := by
      rw [← core_arithmetic_eq_lem_9086, map_div₀]
      linear_combination -e
    have h_log_le_hyp_782 := congrArg O.valuation h_eq_hyp_322
    rw [map_mul, artin_galois_eq_lem_4258, mul_one] at h_log_le_hyp_782
    rw [h_log_le_hyp_782]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hcz ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hconst _))) hcs

theorem schemes_curves_mem_lem_28 (K L : Type) [Field K] [Field L] [Algebra K L] (absDef_460 : Derivation K L L)
    (ω : Ω[L⁄K]) (hω : ω ∈ core_arithmetic_eq_lem_2900 K L) (O : ValuationSubring L)
    (hc : ∀ c : K, algebraMap K L c ∈ O) (hO : ∀ y ∈ O, absDef_460 y ∈ O) :
    absDef_460.liftKaehlerDifferential ω ∈ O := by
  simp only [core_arithmetic_eq_lem_2900, Submodule.mem_iInf] at hω
  have h := hω O hc
  clear hω
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, h_mem_hyp_2236, u, h_mem_hyp_922, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem h_mem_hyp_2236 (hO u h_mem_hyp_922)
  | zero => rw [map_zero]; exact zero_mem O
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul L a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hc a) hx

theorem schemes_curves_le_lem_352 (K L : Type) [Field K] [Field L] [Algebra K L] (absDef_460 : Derivation K L L)
    (hinj : ∀ ω : Ω[L⁄K], absDef_460.liftKaehlerDifferential ω = 0 → ω = 0)
    (hconst : ∀ x : L, (∀ O : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ O) → (∀ y ∈ O, absDef_460 y ∈ O) →
      x ∈ O) → ∃ c : K, x = algebraMap K L c) :
    genus K L ≤ 1 := by
  classical
  let φ : core_arithmetic_eq_lem_2900 K L →ₗ[K] L :=
    (absDef_460.liftKaehlerDifferential.restrictScalars K).comp (core_arithmetic_eq_lem_2900 K L).subtype
  have hφ : ∀ ω, φ ω ∈ K ∙ (1 : L) := by
    intro ω
    obtain ⟨c, hc⟩ := hconst _ fun O hc hO => schemes_curves_mem_lem_28 K L absDef_460 ω ω.2 O hc hO
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [← Algebra.algebraMap_eq_smul_one]; exact hc.symm⟩
  let ψ := φ.codRestrict (K ∙ (1 : L)) hφ
  have hψ : Function.Injective ψ := by
    intro a b hab
    have hab' : absDef_460.liftKaehlerDifferential (a : Ω[L⁄K]) = absDef_460.liftKaehlerDifferential b :=
      congrArg Subtype.val hab
    apply Subtype.ext
    have h0 := hinj ((a : Ω[L⁄K]) - b) (by rw [map_sub]; exact sub_eq_zero.2 hab')
    exact sub_eq_zero.1 h0
  unfold genus
  calc finrank K (core_arithmetic_eq_lem_2900 K L) ≤ finrank K (K ∙ (1 : L)) :=
        LinearMap.finrank_le_finrank_of_injective hψ
    _ ≤ 1 := (finrank_span_singleton one_ne_zero).le

end SchemesCurvesNs32

theorem ArtinGaloisFieldNs10 : CombinatoricsGraphNs30 := by
  intro K F _ _ _ _ _ D u v hC hD hu hu0 h_le_hyp_8720 core_arithmetic_eq_lem_15176 ht
  obtain ⟨L, _, _, _, _, a, hfin, hgen, ha, hL⟩ := SchemesCurvesNs32.SchemesCurvesStruct158 K F hC u
  obtain ⟨absDef_460, hDL⟩ := SchemesCurvesNs32.schemes_curves_eq_lem_2444 K F L D
  obtain ⟨t0, matrix_linear_exists_lem_1318, h_step_hyp_31564⟩ := hC.1
  have h_step_hyp_24056 : absDef_460 (algebraMap F L t0) ≠ 0 := by
    rw [hDL]
    intro h
    have h' : D t0 = 0 := (algebraMap F L).injective (by rw [h, map_zero])
    obtain ⟨c, hc⟩ := hD.ker t0 h'
    exact matrix_linear_exists_lem_1318 (hc ▸ isAlgebraic_algebraMap c)
  have hinj := SchemesCurvesNs32.schemes_curves_eq_zero_lem_132 K F L t0 h_step_hyp_31564 absDef_460 h_step_hyp_24056
  have hK : ∀ (w : Valuation F Γ), Place K w → (∃ t, IsPolynomialRingsIffPred48 (w t) ≠ 0) → ∀ O : ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → (∀ y ∈ O, absDef_460 y ∈ O) ∧ O ∈ points_2 K L :=
    fun w hw h_step_hyp_57022 O hO => SchemesCurvesNs32.schemes_curves_prop_lem_122 K F L D absDef_460 hDL u a hC hD hu hu0 h_le_hyp_8720 ha hgen w hw h_step_hyp_57022 O hO
  refine ⟨L, inferInstance, inferInstance, IsScalarTower.toAlgHom K F L, a, hL, ?_,
    fun i => by simpa using ha i, ?_⟩
  · refine SchemesCurvesNs32.schemes_curves_le_lem_352 K L absDef_460 hinj fun x hx => ?_
    refine SchemesCurvesNs32.schemes_curves_eq_lem_2370 K F L (fun g hg => hD.const g hg) x fun w hw h_step_hyp_57022 O hO => ?_
    exact hx O (hK w hw h_step_hyp_57022 O hO).2.1 (hK w hw h_step_hyp_57022 O hO).1
  · obtain ⟨O, hO⟩ := SchemesCurvesNs32.schemes_curves_iff_lem_166 F L v
    exact ⟨O, (hK v core_arithmetic_eq_lem_15176 ht O hO).2, fun g => by simpa using hO g⟩

end Arithmetic2.LevelSeven.ExplicitInequalities
