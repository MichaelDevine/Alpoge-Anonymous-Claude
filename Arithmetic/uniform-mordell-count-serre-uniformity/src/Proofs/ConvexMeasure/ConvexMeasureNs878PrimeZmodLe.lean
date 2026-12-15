module

public import Proofs.ConvexMeasure.ConvexMeasureNs878ProdConvexMeasure624
public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

theorem prime_zmod_le_lem_6 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem sum_zmod_eq_lem_24 {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : towerBound → R} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂])) := by
  have bij : Function.Bijective g.mulVec :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_of_isUnit hg)
  exact (convex_measure_prop_of_bij_lem_18 (convex_measure_eq_lem_430 h) bij).comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv R))

section ComplexAnalyticNs64
variable [W.IsDense] (D : ConvexMeasureNs90 W) {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))}
theorem schemes_curves_eq_lem_1104 (hp : 3 ≤ p) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i)) :
    MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) E₁ ⊞₂ matrixDerivDef_4 W (j + 1) E₂)
      (convexMeasureDef_818 D (j + 1) γ (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) ⊞₂ convexMeasureDef_818 D (j + 1) γ' (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂]))
      (convexMeasureDef_818 D (j + 1) γ (mvpoly_poly_coeff_ne_zero_lem (zmodZmodDef_58 p 0 (g 0 0)) (zmodZmodDef_58 p 0 (g 0 1)) E₁ E₂) ⊞₂
        convexMeasureDef_818 D (j + 1) γ' (mvpoly_poly_coeff_ne_zero_lem (zmodZmodDef_58 p 0 (g 1 0)) (zmodZmodDef_58 p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u, u', -⟩ := convex_measure_iff_lem_102.1 (sum_zmod_eq_lem_24 h hg)
  have convex_measure_ne_zero_lem_166 : ∀ α i, ConvexMeasureNs1140 p (![γ, γ'] α i) := Fin.forall_fin_two.2 ⟨hγ, hγ'⟩
  have := artin_galois_eq_lem_7100 (D := D) (convex_measure_eq_lem_430 h) g hg ![γ, γ'] convex_measure_ne_zero_lem_166
    (fun α => convexMeasureDef_818 D (j + 1) (![γ, γ'] α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) ![E₁, E₂]))
    (fun α => (convex_measure_eq_lem_2480 (convex_measure_ne_zero_lem_166 α)).eqv.polynomial_rings_exists_lem ((Fin.forall_fin_two (p := fun α => MatrixLinearNs1134 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) ![E₁, E₂]))).2
      ⟨u, u'⟩ α)) (fun _ => convex_measure_eq_zero_lem_328 _ _) hp
  rw [zmodDef_30, convex_measure_eq_lem_4176, convex_measure_eq_lem_4176, convex_measure_eq_lem_4176] at this
  have e : ∀ α (γ : ℕ → ℝ → ℝ≥0), (core_arithmetic_prop_lem_1546 (Finset.range (j + 1)) fun i => D.zmod_eq_of_measurable_lem_2 (γ i) (zmodZmodDef_18 i (g α) ![E₁, E₂])) =
      convexMeasureDef_818 D (j + 1) γ (mvpoly_poly_coeff_ne_zero_lem (zmodZmodDef_58 p 0 (g α 0)) (zmodZmodDef_58 p 0 (g α 1)) E₁ E₂) := fun α γ => convex_measure_eq_lem_5068 fun i hi => by
    rw [convex_measure_eq_of_zmod_lem_366 _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16]
  rwa [e, e] at this

theorem convex_measure_eq_lem_3940 (hp : 3 ≤ p) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) : MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) E₁ ⊞₂ matrixDerivDef_4 W (j + 1) E₂)
    (IsMvpolyPolyIdealEqZeroPred12 W fun ω => E₁ ω + E₂ ω) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_coeff_ne_zero_lem 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  have hg : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have one : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    have : Fact (1 < p ^ (j + 1)) := ⟨prime_zmod_le_lem_6 p j⟩
    simp [zmodZmodDef_58, ZMod.val_one]
  have zero : zmodZmodDef_58 p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [zmodZmodDef_58]
  obtain ⟨u, u', -⟩ := convex_measure_iff_lem_102.1 (sum_zmod_eq_lem_24 h hg)
  have := schemes_curves_eq_lem_1104 D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => ConvexMeasureNs1140.const 1) fun _ => ConvexMeasureNs1140.const 0
  have e : mvpoly_poly_coeff_ne_zero_lem 0 1 E₁ E₂ = E₂ := funext fun ω => by simp [mvpoly_poly_coeff_ne_zero_lem]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one, zero, e] at this
  rw [convex_measure_eq_zero_lem_284 D u', convex_measure_eq_zero_lem_284 D (convex_measure_iff_lem_102.1 h).2.1, convex_measure_eq_lem_2852, convex_measure_eq_lem_2852, convex_measure_eq_of_zmod_lem_620 u,
    convex_measure_eq_of_zmod_lem_620 (convex_measure_iff_lem_102.1 (convex_measure_prop_of_zmod_lem_168 one_ne_zero 1 h)).1] at this
  convert this using 2
  funext ω
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
end ComplexAnalyticNs64

abbrev coreArithmeticDef_1968 (p j l : ℕ) : CombinatoricsGraphNs16 := val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 l)
abbrev zmodDef_278 (p j l : ℕ) : towerBound → ZMod (p ^ (j + 1)) := artinGaloisDef_1418 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j)
def IsPrimeIffPred4 (p j a b : ℕ) : Finset CombinatoricsGraphNs16 := {coreArithmeticDef_1968 p j a} ∪ {coreArithmeticDef_1968 p j b}

omit [Fact p.Prime] in
theorem prime_iff_lem_12 {a b : ℕ} : coreArithmeticDef_1968 p j a = coreArithmeticDef_1968 p j b ↔ a = b :=
  ⟨fun h => convexMeasureDef_470.injective (congrArg Prod.snd h), fun h => h ▸ rfl⟩
omit [Fact p.Prime] in
theorem convex_measure_eq_lem_748 (l : ℕ) : zmodDef_278 p j l = artinGaloisDef_50 _ (convexMeasureDef_470 l) := matrix_linear_eq_lem_716 _ l
theorem zmod_eq_lem_800 (l : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (j + 1)) := ⟨prime_zmod_le_lem_6 p j⟩
  simp [zmodZmodDef_66, zmodZmodDef_58, ZMod.val_one]
theorem matrix_linear_ne_zero_lem_162 (l : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) ≠ 0 := by simp [zmod_eq_lem_800]
theorem convex_measure_eq_lem_2302 (l : ℕ) : GeneralPosition {coreArithmeticDef_1968 p j l} (zmodDef_278 p j l) :=
  ⟨submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_162 l), convex_measure_eq_lem_748 (p := p) (j := j) l ▸ convex_measure_lt_lem_230 (prime_zmod_le_lem_6 p j) _⟩
theorem prime_disjoint_ne_lem_2 {a b : ℕ} (h : a ≠ b) : GeneralPosition (IsPrimeIffPred4 p j a b) (mvpoly_poly_eq_lem_28 (zmodDef_278 p j a) (zmodDef_278 p j b)) :=
  (convex_measure_eq_lem_2302 a).mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_2302 b) (by simpa [prime_iff_lem_12] using h)
omit [Fact p.Prime] in
theorem disjoint_eq_lem_14 {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : Disjoint (IsPrimeIffPred4 p j a b) (IsPrimeIffPred4 p j c d) := by
  simp only [IsPrimeIffPred4, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton, ne_eq, prime_iff_lem_12]
  tauto

structure ConvexMeasureNs108 (W : primeZmodDef_40 p) (j d : ℕ) (Ξ h_step_hyp_16826 : W.M.F) : Prop where
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826
  inv : ∀ x : W.M.F, ConvexMeasureConeNs18 x → FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 x ∧ tensorLiouvilleDef_126 Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, ConvexMeasureConeNs26 (IsPrimeIffPred4 p j a b) x → ConvexMeasureConeNs26 (IsPrimeIffPred4 p j a b) y →
    convexMeasureDef_746 Ξ x y = convexMeasureDef_746 (matrixDerivDef_4 W (j + 1) (zmodDef_278 p j a) ⊞₂ matrixDerivDef_4 W (j + 1) (zmodDef_278 p j b)) x y
  zmodZmodDef_58 : ∀ (D : ConvexMeasureNs90 W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, ConvexMeasureNs1140 p (γ i)) → ∀ L, MatrixLinearNs1134 L →
    (∀ i < j + 1, IsConvexMeasureEqPred184 (zmodZmodDef_58 p i ∘ L) fun ω (α : Fin d) => zmodZmodDef_58 p i (zmodDef_278 p j α ω)) →
    FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (convexMeasureDef_818 D (j + 1) γ L)
  neg : ∀ I ⊆ IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (convexMeasureDef_424 W I)

variable [W.IsDense]
theorem convex_measure_eq_of_zmod_lem_422 {n : ℕ} {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (matrixDerivDef_4 W n E) ∧ ConvexMeasureConeNs2 E (matrixDerivDef_4 W n E) := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  obtain ⟨E', -, i⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 i.symm
  exact (convex_measure_prop_of_zmod_lem_252 (D := D) hE hB).2.1

theorem convex_measure_exists_lem_546 (W : primeZmodDef_40 p) [W.IsDense] (j d : ℕ) : ∃ Ξ h_step_hyp_16826, ConvexMeasureNs108 W j d Ξ h_step_hyp_16826 := by
  have hE : MatrixLinearNs1134 fun ω (α : Fin d) => zmodDef_278 p j α ω := matrix_linear_eq_lem_5946 (1 : MatrixLinearNs806 p j) Fin.valEmbedding
  have hB : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)).Is fun ω (α : Fin d) => zmodDef_278 p j α ω := by
    simpa only [convex_measure_eq_lem_748] using matrix_linear_eq_lem_3212 convexMeasureDef_470 (prime_zmod_le_lem_6 p j) d
  obtain ⟨h_step_hyp_16826, matrix_linear_eq_lem_3368, h_step_hyp_60028, h_step_hyp_14858, -, zmodZmodDef_58⟩ := convex_measure_exists_of_zmod_lem_10 (W := W) hE hB
  have IsMvpolyPolyMvpolyLePred2 : ∀ l, ConvexMeasureConeNs14 (matrixDerivDef_4 W (j + 1) (zmodDef_278 p j l)) ∧ ConvexMeasureConeNs2 (zmodDef_278 p j l) (matrixDerivDef_4 W (j + 1) (zmodDef_278 p j l)) := fun l =>
    convex_measure_eq_of_zmod_lem_422 (convex_measure_eq_lem_2302 l).deriv_norm_eventually_lem
  have h_step_hyp_53340 : ∀ (D : ConvexMeasureNs90 W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, ConvexMeasureNs1140 p (γ i)) → ∀ L, MatrixLinearNs1134 L →
      (∀ i < j + 1, IsConvexMeasureEqPred184 (MatrixLinearNs370.zmodZmodDef_58 p i ∘ L) fun ω (α : Fin d) => MatrixLinearNs370.zmodZmodDef_58 p i (zmodDef_278 p j α ω)) →
      FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) fun α : Fin d => zmodDef_278 p j α) h_step_hyp_16826 (convexMeasureDef_818 D (j + 1) γ L) := fun D γ hγ L hL h =>
    (abs_prop_lem_42 matrix_linear_eq_lem_3368).core_arithmetic_prop_lem_1546 fun i hi => zmodZmodDef_58 i (Finset.mem_range.1 hi) _
      (((D.eqv _ (hγ i)).polynomial_rings_exists_lem (hL.comp (zmod_eq_lem_1084 (Finset.mem_range.1 hi)))).mono (h i (Finset.mem_range.1 hi)))
  refine ⟨_, h_step_hyp_16826, matrix_linear_eq_lem_3368, fun x hx => ?_, fun a ha b hb hab x y hx hy => ?_, h_step_hyp_53340, fun I hI => ?_⟩
  · have := convex_measure_eq_zero_lem_154 matrix_linear_eq_lem_3368 ⟨h_step_hyp_60028.1, h_step_hyp_60028.2.convex_measure_eq_lem_4508⟩ ⟨h_step_hyp_14858.1, h_step_hyp_14858.2.convex_measure_eq_lem_4508⟩ hx
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨𝒦, flat, mem, coreArithmeticDef_824⟩ := convex_measure_mem_lem_294 (convex_measure_iff_lem_316.1 hE).2 fun α : Fin d => IsMvpolyPolyMvpolyLePred2 α
    let s : Finset (Fin d) := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩
    have cone : ConvexMeasureConeNs22 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have coeff_ne_zero_of_val_lem : (⟨b, hb⟩ : Fin d) ≠ ⟨a, ha⟩ := by simpa using hab.symm
    have e : Finset.univ = insert ⟨a, ha⟩ (insert ⟨b, hb⟩ s) := by
      rw [Finset.insert_erase (by simpa using coeff_ne_zero_of_val_lem), Finset.insert_erase (Finset.mem_univ _)]
    rw [zmodDef_30, e, convex_measure_eq_lem_5106 flat (by simp [s, coeff_ne_zero_of_val_lem.symm]) fun i _ => mem i,
      convex_measure_eq_lem_5106 flat (by simp [s]) fun i _ => mem i,
      ← flat.convex_measure_eq_lem_18 (mem _) (mem _) (cone.core_arithmetic_prop_lem_1546 fun i _ => mem i)]
    refine convex_measure_eq_of_disjoint_lem_48 (J := s.image fun α : Fin d => coreArithmeticDef_1968 p j α) ?_ (coreArithmeticDef_824 _ (cone.core_arithmetic_prop_lem_1546 fun i _ => mem i))
      ((closed_disjoint_abs_exists_lem _).1.core_arithmetic_prop_lem_1546 fun α hα => ((convex_measure_eq_lem_2302 α).convex_measure_prop_lem_1182 (IsMvpolyPolyMvpolyLePred2 α).2).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((closed_disjoint_abs_exists_lem _).1.box _ (((convex_measure_eq_lem_2302 a).convex_measure_prop_lem_1182 (IsMvpolyPolyMvpolyLePred2 a).2).mono Finset.subset_union_left) _
        (((convex_measure_eq_lem_2302 b).convex_measure_prop_lem_1182 (IsMvpolyPolyMvpolyLePred2 b).2).mono Finset.subset_union_right)) hx hy
    simp +contextual [prime_iff_lem_12, s, Fin.ext_iff]
  · obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
    have all : FilteredRingGrading.WittSubspacePointsNs4 _ h_step_hyp_16826 (convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) := (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (by
      rw [← disjoint_eq_lem_66, ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_5946 (convex_measure_eq_zero_lem_12 _) (convex_measure_eq_zero_lem_62 h_step_hyp_60028.2).symm (convex_measure_eq_zero_lem_62 h_step_hyp_14858.2).symm, matrix_linear_eq_lem_3368,
        convex_measure_eq_zero_lem_128])
    have step : ∀ J ⊆ IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d, Disjoint I J →
        FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) fun α : Fin d => zmodDef_278 p j α) h_step_hyp_16826 (convexMeasureDef_424 W (I ∪ J)) →
        FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) fun α : Fin d => zmodDef_278 p j α) h_step_hyp_16826 (convexMeasureDef_424 W I) := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert n J hn ih =>
        intro sub hd h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (sub (Finset.mem_insert_self _ _))
        rw [Finset.disjoint_insert_right] at hd
        refine ih ((Finset.subset_insert _ _).trans sub) hd.2 ?_
        rw [(convex_measure_eq_lem_2302 (p := p) (j := j) l).convex_measure_eq_of_disjoint_lem_68 (by simp [hn, hd.1]), ← convex_measure_eq_of_zmod_lem_620 (D := D) (convex_measure_eq_lem_2302 l).deriv_norm_eventually_lem]
        refine (abs_prop_lem_42 matrix_linear_eq_lem_3368).box _ (h_step_hyp_53340 D _ (fun _ => ConvexMeasureNs1140.const 1) _ (convex_measure_eq_lem_2302 l).deriv_norm_eventually_lem
          fun i _ _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩) _ ?_
        rwa [Finset.union_assoc, Finset.union_comm J, ← Finset.insert_eq]
    exact step (_ \ I) Finset.sdiff_subset Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hI])

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
