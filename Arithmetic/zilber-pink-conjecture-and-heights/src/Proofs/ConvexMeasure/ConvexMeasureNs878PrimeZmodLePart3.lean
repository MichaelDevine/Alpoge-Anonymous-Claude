module

public import Proofs.ConvexMeasure.CoreArithmeticNs488ProdConvexMeasure624
public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart7

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 (GeneralPosition convex_measure_eq_lem_4176 convex_measure_eq_of_disjoint_lem_48 abs_prop_lem_42 convex_measure_eq_zero_lem_328 disjoint_eq_lem_66)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 (convex_measure_eq_lem_526)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_iff_lem_158 convex_measure_eq_lem_7544)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_zero_lem_154 convex_measure_mem_lem_294 convex_measure_eq_lem_5106 closed_disjoint_abs_exists_lem convexMeasureDef_746 sum_eq_zero_of_submodule_card_lem)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_lt_lem_230 matrix_linear_eq_lem_3212 discr_measurable_eq_lem convex_measure_iff_lem_316)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

theorem prime_zmod_le_lem_6 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem sum_zmod_eq_lem_24 {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : towerBound → R} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂])) := by
  convert convex_measure_prop_of_bij_lem_18 h (f := fun x => (g.mulVec ![x.1, x.2] 0, g.mulVec ![x.1, x.2] 1))
    (Finite.injective_iff_bijective.1 fun x y e => by
      have := Matrix.mulVec_injective_of_isUnit hg (funext fun i => by
        fin_cases i; exacts [congrArg Prod.fst e, congrArg Prod.snd e])
      exact Prod.ext (congrFun this 0) (congrFun this 1)) using 1
  funext ω
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem zmod_lt_lem_8 : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  haveI : Fact (1 < p ^ (j + 1)) := ⟨prime_zmod_le_lem_6 p j⟩
  simp [zmodZmodDef_58, ZMod.val_one]
section ComplexAnalyticNs64
variable [W.IsDense] (D : ConvexMeasureNs90 W) {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))}
theorem schemes_curves_eq_lem_1104 (hp : 3 ≤ p) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i)) :
    MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) E₁ ⊞₂ matrixDerivDef_4 W (j + 1) E₂)
      (convexMeasureDef_818 D (j + 1) γ (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) ⊞₂ convexMeasureDef_818 D (j + 1) γ' (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂]))
      (convexMeasureDef_818 D (j + 1) γ (mvpoly_poly_coeff_ne_zero_lem (zmodZmodDef_58 p 0 (g 0 0)) (zmodZmodDef_58 p 0 (g 0 1)) E₁ E₂) ⊞₂
        convexMeasureDef_818 D (j + 1) γ' (mvpoly_poly_coeff_ne_zero_lem (zmodZmodDef_58 p 0 (g 1 0)) (zmodZmodDef_58 p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u₀, u₁, -⟩ := convex_measure_iff_lem_102.1 (sum_zmod_eq_lem_24 h hg)
  have := artin_galois_eq_lem_7100 (D := D) (convex_measure_eq_lem_430 h) g hg ![γ, γ'] (fun α => by fin_cases α <;> assumption)
    (fun α => convexMeasureDef_818 D (j + 1) (![γ, γ'] α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) ![E₁, E₂]))
    (fun α => by fin_cases α; exacts [(convex_measure_eq_lem_2480 hγ).eqv.polynomial_rings_exists_lem u₀, (convex_measure_eq_lem_2480 hγ').eqv.polynomial_rings_exists_lem u₁])
    (fun α => convex_measure_eq_zero_lem_328 _ _) hp
  simp [zmodDef_30, convex_measure_eq_lem_4176] at this
  convert this using 2 <;>
  · unfold convexMeasureDef_818
    refine convex_measure_eq_lem_5068 fun i hi => ?_
    rw [convex_measure_eq_of_zmod_lem_366 _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
theorem convex_measure_eq_lem_3940 (hp : 3 ≤ p) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) : MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) E₁ ⊞₂ matrixDerivDef_4 W (j + 1) E₂)
    (IsMvpolyPolyIdealEqZeroPred12 W fun ω => E₁ ω + E₂ ω) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_coeff_ne_zero_lem 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  have d₀ : zmodZmodDef_58 p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [zmodZmodDef_58]
  have hg : IsUnit (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    simp [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u₀, u₁, -⟩ := convex_measure_iff_lem_102.1 (sum_zmod_eq_lem_24 h hg)
  have v₀ := (convex_measure_iff_lem_102.1 (convex_measure_prop_of_zmod_lem_168 one_ne_zero 1 h)).1
  have v₁ := (convex_measure_iff_lem_102.1 (convex_measure_prop_of_zmod_lem_168 one_ne_zero 0 h)).1
  have := schemes_curves_eq_lem_1104 D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => ConvexMeasureNs1140.const 1)
    (fun _ => ConvexMeasureNs1140.const 0)
  simp [zmod_lt_lem_8, d₀] at this u₀ u₁
  rw [convex_measure_eq_zero_lem_284 D u₁, convex_measure_eq_zero_lem_284 D v₁, convex_measure_eq_lem_2852, convex_measure_eq_lem_2852, convex_measure_eq_of_zmod_lem_620 u₀, convex_measure_eq_of_zmod_lem_620 v₀] at this
  convert this using 2
  funext ω
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
end ComplexAnalyticNs64

abbrev coreArithmeticDef_1968 (p j l : ℕ) : CombinatoricsGraphNs16 := val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 l)
abbrev zmodDef_278 (p j l : ℕ) : towerBound → ZMod (p ^ (j + 1)) := artinGaloisDef_1418 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j)
def IsPrimeIffPred4 (p j a b : ℕ) : Finset CombinatoricsGraphNs16 := {coreArithmeticDef_1968 p j a} ∪ {coreArithmeticDef_1968 p j b}

omit [Fact p.Prime] in
theorem prime_iff_lem_12 {a b : ℕ} : coreArithmeticDef_1968 p j a = coreArithmeticDef_1968 p j b ↔ a = b :=
  ⟨fun e => convexMeasureDef_470.injective (congrArg Prod.snd e :), fun e => e ▸ rfl⟩
omit [Fact p.Prime] in
theorem convex_measure_eq_lem_748 (l : ℕ) : zmodDef_278 p j l = artinGaloisDef_50 _ (convexMeasureDef_470 l) := matrix_linear_eq_lem_716 convexMeasureDef_470 l
theorem zmod_eq_lem_800 (l : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) = Finsupp.single l 1 := by
  rw [zmodZmodDef_66, Finsupp.mapRange_single, zmod_lt_lem_8]
theorem matrix_linear_ne_zero_lem_162 (l : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) ≠ 0 := by
  rw [zmod_eq_lem_800]
  exact Finsupp.single_ne_zero.2 one_ne_zero
theorem convex_measure_eq_lem_2302 (l : ℕ) : GeneralPosition {coreArithmeticDef_1968 p j l} (zmodDef_278 p j l) := by
  refine ⟨submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_162 l), ?_⟩
  rw [convex_measure_eq_lem_748]
  exact convex_measure_lt_lem_230 (prime_zmod_le_lem_6 p j) _
theorem prime_disjoint_ne_lem_2 {a b : ℕ} (h : a ≠ b) : GeneralPosition (IsPrimeIffPred4 p j a b) (mvpoly_poly_eq_lem_28 (zmodDef_278 p j a) (zmodDef_278 p j b)) :=
  (convex_measure_eq_lem_2302 a).mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_2302 b) (Finset.disjoint_singleton.2 fun e => h (prime_iff_lem_12.1 e))
omit [Fact p.Prime] in
theorem disjoint_eq_lem_14 {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Disjoint (IsPrimeIffPred4 p j a b) (IsPrimeIffPred4 p j c d) := by
  simp [IsPrimeIffPred4, prime_iff_lem_12]
  tauto
structure ConvexMeasureNs108 (W : primeZmodDef_40 p) (j d : ℕ) (Ξ h_step_hyp_16826 : W.M.F) : Prop where
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826
  inv : ∀ x : W.M.F, ConvexMeasureConeNs18 x → FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 x ∧ tensorLiouvilleDef_126 Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, ConvexMeasureConeNs26 (IsPrimeIffPred4 p j a b) x →
    ConvexMeasureConeNs26 (IsPrimeIffPred4 p j a b) y →
    convexMeasureDef_746 Ξ x y = convexMeasureDef_746 (matrixDerivDef_4 W (j + 1) (zmodDef_278 p j a) ⊞₂ matrixDerivDef_4 W (j + 1) (zmodDef_278 p j b)) x y
  zmodZmodDef_58 : ∀ (D : ConvexMeasureNs90 W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, ConvexMeasureNs1140 p (γ i)) → ∀ L, MatrixLinearNs1134 L →
    (∀ i < j + 1, IsConvexMeasureEqPred184 (zmodZmodDef_58 p i ∘ L) fun ω (α : Fin d) => zmodZmodDef_58 p i (zmodDef_278 p j α ω)) →
    FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (convexMeasureDef_818 D (j + 1) γ L)
  neg : ∀ I ⊆ IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (convexMeasureDef_424 W I)

variable [W.IsDense]
theorem convex_measure_eq_of_zmod_lem_422 {n : ℕ} {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ConvexMeasureConeNs14 (matrixDerivDef_4 W n E) ∧ ConvexMeasureConeNs2 E (matrixDerivDef_4 W n E) := by
  obtain ⟨E', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  exact (convex_measure_prop_of_zmod_lem_252 (D := convex_measure_eq_lem_3700.some) hE hB).2.1
theorem convex_measure_exists_lem_546 (W : primeZmodDef_40 p) [W.IsDense] (j d : ℕ) : ∃ Ξ h_step_hyp_16826, ConvexMeasureNs108 W j d Ξ h_step_hyp_16826 := by
  classical
  have hq := prime_zmod_le_lem_6 p j
  haveI : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  have hE : MatrixLinearNs1134 fun ω (α : Fin d) => zmodDef_278 p j α ω := by
    simpa [convex_measure_eq_lem_748] using convex_measure_eq_lem_5760 hq (Fin.valEmbedding.trans convexMeasureDef_470)
  obtain ⟨h_step_hyp_16826, matrix_linear_eq_lem_3368, ⟨h_step_hyp_33544, h_step_hyp_43012⟩, ⟨h_step_hyp_48950, h_step_hyp_16124⟩, -, h_step_hyp_40456⟩ :=
    convex_measure_exists_of_zmod_lem_10 (W := W) hE (by simpa [convex_measure_eq_lem_748] using matrix_linear_eq_lem_3212 convexMeasureDef_470 hq d)
  have core_arithmetic_eq_lem_18448 := fun (y : W.M.F) => convex_measure_eq_zero_lem_154 (p := y) matrix_linear_eq_lem_3368 ⟨h_step_hyp_33544, h_step_hyp_43012.convex_measure_eq_lem_4508⟩ ⟨h_step_hyp_48950, h_step_hyp_16124.convex_measure_eq_lem_4508⟩
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  have artinGaloisDef_1138 : ∀ I, GeneralPosition I (IsPrimeLePred116 I) := fun I => ⟨discr_measurable_eq_lem I, CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 (convex_measure_iff_lem_304 I)⟩
  have matrix_exists_lem_38 : ∀ I ⊆ IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d,
      FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) fun α : Fin d => zmodDef_278 p j α) h_step_hyp_16826 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ => (core_arithmetic_eq_lem_18448 _ fun g => convex_measure_eq_lem_6708
        (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 ∅) g (funext fun _ => funext fun ⟨_, h⟩ => absurd h (by simp))).1
    | insert n I hn ih =>
      intro hI
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hI (Finset.mem_insert_self _ _))
      have convexMeasureDef_662 := convex_measure_eq_lem_2302 (p := p) (j := j) l
      have hd := Finset.disjoint_singleton_left.2 hn
      rw [Finset.insert_eq, show IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 ({coreArithmeticDef_1968 p j l} ∪ I)) = _ from
        (convexMeasureDef_662.mvpoly_poly_eq_lem_28 (artinGaloisDef_1138 I) hd).is.top.trans (convex_measure_eq_zero_lem_1022 (convexMeasureDef_662.mvpoly_poly_val_le_lem (artinGaloisDef_1138 I) hd)).1]
      exact (abs_prop_lem_42 matrix_linear_eq_lem_3368).box _ (convex_measure_eq_of_zmod_lem_620 (D := D) convexMeasureDef_662.deriv_norm_eventually_lem ▸ (abs_prop_lem_42 matrix_linear_eq_lem_3368).core_arithmetic_prop_lem_1546
        fun i hi => by
          rw [Finset.mem_range] at hi
          exact h_step_hyp_40456 i hi _ (((D.eqv _ (ConvexMeasureNs1140.const 1)).polynomial_rings_exists_lem (convexMeasureDef_662.deriv_norm_eventually_lem.comp (zmod_eq_lem_1084 hi))).mono
            fun _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩)) _
        (ih fun m hm => hI (Finset.mem_insert_of_mem hm))
  have abs_eq_zero_fld : ∀ α : ℕ, ConvexMeasureConeNs26 {coreArithmeticDef_1968 p j α} (matrixDerivDef_4 W (j + 1) (zmodDef_278 p j α)) := fun α =>
    (convex_measure_eq_lem_2302 α).convex_measure_prop_lem_1182 (convex_measure_eq_of_zmod_lem_422 (convex_measure_eq_lem_2302 α).deriv_norm_eventually_lem).2
  refine ⟨_, h_step_hyp_16826, matrix_linear_eq_lem_3368, fun x hx => (core_arithmetic_eq_lem_18448 x hx).imp_right And.left,
    fun a ha b hb hab x y hx hy => ?_, fun D γ hγ L hL h_step_hyp_27402 => (abs_prop_lem_42 matrix_linear_eq_lem_3368).core_arithmetic_prop_lem_1546
      fun i hi => by
        rw [Finset.mem_range] at hi
        exact h_step_hyp_40456 i hi _ (((D.eqv _ (hγ i)).polynomial_rings_exists_lem (hL.comp (zmod_eq_lem_1084 hi))).mono (h_step_hyp_27402 i hi)),
    fun I hI => ?_⟩
  · obtain ⟨𝒦, flat, mem, coreArithmeticDef_824⟩ := convex_measure_mem_lem_294 (convex_measure_iff_lem_316.1 hE).2
      (x := fun α : Fin d => matrixDerivDef_4 W (j + 1) (zmodDef_278 p j α)) fun α => convex_measure_eq_of_zmod_lem_422 ((convex_measure_iff_lem_316.1 hE).1 α)
    have cone : ConvexMeasureConeNs22 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have := CoreArithmeticNs488.convex_measure_eq_lem_4402 flat (mem ⟨a, ha⟩) flat.zero (mem ⟨b, hb⟩)
      (cone.core_arithmetic_prop_lem_1546 (s := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩) fun α _ => mem α)
    rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at this
    rw [zmodDef_30, ← Finset.insert_erase (Finset.mem_univ (⟨a, ha⟩ : Fin d)), ← Finset.insert_erase
      (Finset.mem_erase.2 ⟨fun e => hab (congrArg Fin.val e).symm,
        Finset.mem_univ (⟨b, hb⟩ : Fin d)⟩),
      convex_measure_eq_lem_5106 flat (by simp [Fin.ext_iff, hab]) fun i _ => mem i,
      convex_measure_eq_lem_5106 flat (by simp) fun i _ => mem i]
    refine (congrArg (convexMeasureDef_746 · x y) this).trans (convex_measure_eq_of_disjoint_lem_48
      (J := ((Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).image fun α : Fin d => coreArithmeticDef_1968 p j (α : ℕ)) ?_
      (coreArithmeticDef_824 _ (cone.core_arithmetic_prop_lem_1546 fun α _ => mem α)) ((closed_disjoint_abs_exists_lem _).1.core_arithmetic_prop_lem_1546 fun α hα =>
        (abs_eq_zero_fld α).mono (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((closed_disjoint_abs_exists_lem _).1.box _ ((abs_eq_zero_fld a).mono Finset.subset_union_left) _
        ((abs_eq_zero_fld b).mono Finset.subset_union_right)) hx hy)
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_erase, IsPrimeIffPred4, Finset.mem_union,
      Finset.mem_singleton]
    rintro _ ⟨α, ⟨h₁, h₂, -⟩, rfl⟩ (e | e)
    exacts [h₂ (Fin.ext (prime_iff_lem_12.1 e)), h₁ (Fin.ext (prime_iff_lem_12.1 e))]
  ·
    rw [(artinGaloisDef_1138 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d \ I)).convex_measure_eq_of_disjoint_lem_68 Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hI]
    refine (abs_prop_lem_42 matrix_linear_eq_lem_3368).box _ (matrix_exists_lem_38 _ Finset.sdiff_subset) _ ?_
    have top := (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (matrix_exists_lem_38 _ subset_rfl)
    have p₁ := convex_measure_eq_lem_526 (WittSubspaceNs122.matrix_linear_eq_lem_3368 _) (WittSubspaceNs122.convex_measure_eq_lem_4804 (W := W) h_step_hyp_43012)
    have p₂ := convex_measure_eq_lem_526 (WittSubspaceNs122.matrix_linear_eq_lem_3368 _) (WittSubspaceNs122.convex_measure_eq_lem_4804 (W := W) h_step_hyp_16124)
    simp only [CoreArithmeticNs3666.ConvexMeasureNs1122, disjoint_eq_lem_66,
      show ∀ I, (WittSubspaceNs122.core_arithmetic_le_lem_6 I).top W = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) from fun _ => rfl] at p₁ p₂
    rw [Set.mem_setOf_eq, matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330, convex_measure_eq_lem_500 (convexMeasureDef_424 W _), convex_measure_eq_lem_500 (convexMeasureDef_424 W _)]
    rw [convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W _), convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W _)] at top
    linarith
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
