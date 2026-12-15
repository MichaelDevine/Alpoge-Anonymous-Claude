import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs468AbelianHeights284
import Proofs.AbelianHeights.AbelianHeightsNs468AbelianHeights396
import Proofs.AbelianHeights.CAbelianHeightsEqPart2
import Proofs.AbelianHeights.AbelianHeightsNs270AbelianHeightsNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

noncomputable section

section WittSubspaceNs1056

variable {K : Type} [Field K] [NumberField K]

theorem abelian_heights_eq_lem_1058 (w : AlgebraicClosure K) : IsAlgebraic ℚ w := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact Algebra.IsAlgebraic.isAlgebraic w

theorem abelian_heights_eq_lem_978 (ι : AlgebraicClosure K →+* ℂ) (w : AlgebraicClosure K) : IsAlgebraic ℚ (ι w) := by
  obtain ⟨p, hp0, hp⟩ := abelian_heights_eq_lem_1058 w
  refine ⟨p, hp0, ?_⟩
  have := Polynomial.aeval_algHom_apply ι.toRatAlgHom w p
  rw [hp, map_zero] at this
  exact this

theorem abelian_heights_exists_lem_118 (ι : AlgebraicClosure K →+* ℂ) (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ w, ι w = z := by
  obtain ⟨p, hp0, hp⟩ := hz
  set q := p.map (algebraMap ℚ (AlgebraicClosure K)) with hq
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hroots := hsplit.roots_map ι
  have hqm : q.map ι = p.map (algebraMap ℚ ℂ) := by
    rw [hq, Polynomial.map_map]
    congr 1
    ext r
    simp
  have hz' : z ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hp0), IsRoot, eval_map, ← aeval_def]
    exact hp
  rw [← hqm, hroots, Multiset.mem_map] at hz'
  obtain ⟨w, -, hw⟩ := hz'
  exact ⟨w, hw⟩

end WittSubspaceNs1056

section Transfer

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

def injDef_44 : (CoreArithmeticNs2748 l).toAffine.Point →+ (CoreArithmeticNs2748 (ι l)).toAffine.Point :=
  (AbelianHeightsNs446.C.abelian_heights_eq_lem_282 (AlgebraicClosure K) ℂ ι l).choose

theorem inj_exists_lem_36 : Function.Injective (injDef_44 ι l) :=
  (AbelianHeightsNs446.C.abelian_heights_eq_lem_282 (AlgebraicClosure K) ℂ ι l).choose_spec.1

theorem abelian_heights_eq_lem_1794 (x y : AlgebraicClosure K) (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y) :
    ∃ h' : (CoreArithmeticNs2748 (ι l)).toAffine.Nonsingular (ι x) (ι y), injDef_44 ι l (.some x y h) = .some _ _ h' :=
  (AbelianHeightsNs446.C.abelian_heights_eq_lem_282 (AlgebraicClosure K) ℂ ι l).choose_spec.2 x y h

theorem abelian_heights_iff_lem_8 (x y : AlgebraicClosure K) :
    (CoreArithmeticNs2748 (ι l)).toAffine.Nonsingular (ι x) (ι y) ↔ (CoreArithmeticNs2748 l).toAffine.Nonsingular x y := by
  have hW : (CoreArithmeticNs2748 l).toAffine.map ι = (CoreArithmeticNs2748 (ι l)).toAffine := by
    ext <;> simp [CoreArithmeticNs2748, polynomial_rings_le_lem_2]
  rw [← hW]
  exact (CoreArithmeticNs2748 l).toAffine.map_nonsingular ι.injective x y

theorem abelian_heights_mem_lem_82 (x y : ℂ) (h : (CoreArithmeticNs2748 (ι l)).toAffine.Nonsingular x y)
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : Point.some x y h ∈ (injDef_44 ι l).range := by
  obtain ⟨a, rfl⟩ := abelian_heights_exists_lem_118 ι x hx
  obtain ⟨b, rfl⟩ := abelian_heights_exists_lem_118 ι y hy
  have hab := (abelian_heights_iff_lem_8 ι l a b).mp h
  obtain ⟨h', e⟩ := abelian_heights_eq_lem_1794 ι l a b hab
  exact ⟨_, e⟩

theorem abelian_heights_prop_lem_388 (R : (CoreArithmeticNs2748 (ι l)).toAffine.Point) (hR : R ∈ (injDef_44 ι l).range) :
    IsAlgebraic ℚ (wittSubspaceDef_1026 R) ∧ IsAlgebraic ℚ (AbelianHeightsNs446.V.absDef_186 R) := by
  obtain ⟨Q, rfl⟩ := hR
  rcases Q with _ | ⟨x, y, h⟩
  · show IsAlgebraic ℚ (wittSubspaceDef_1026 (injDef_44 ι l 0)) ∧ IsAlgebraic ℚ (AbelianHeightsNs446.V.absDef_186 (injDef_44 ι l 0))
    rw [map_zero]; exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
  · obtain ⟨h', e⟩ := abelian_heights_eq_lem_1794 ι l x y h
    rw [e]; exact ⟨abelian_heights_eq_lem_978 ι x, abelian_heights_eq_lem_978 ι y⟩

theorem abelian_heights_mem_lem_60 (T : (CoreArithmeticNs2748 (ι l)).toAffine.Point) (hT : addOrderOf T ≠ 0) :
    T ∈ (injDef_44 ι l).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨hx, hy⟩ := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_iff_lem_138 (ι l) (abelian_heights_eq_lem_978 ι l) x y h hT
    exact abelian_heights_mem_lem_82 ι l x y h hx hy

theorem abelian_heights_iff_lem_4 (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  (mem_algebraicClosure_iff).symm

end Transfer

section IsNcardAbsExistsPred24

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : polyDef_8 L (polynomial_rings_le_lem_2 (ι l)) = f (ι l)) (β : ℂ)

include hf in
theorem abelian_heights_mem_lem_72 (hβ : β ≠ 0) (h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (T : (CoreArithmeticNs2748 (ι l)).toAffine.Point) (hT : T ∈ abelianHeightsDef_624 L (abelianHeightsDef_284 L β hβ) (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l))) :
    T ∈ (injDef_44 ι l).range := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := surj_iff_lem_10 (ι l) L hf
  have := abelian_heights_finite_lem_2 (ι l) L (abelianHeightsDef_284 L β hβ) matrix_linear_le_lem_250 det_exists_lem_30 (poly_le_lem_22 L β hβ h_step_hyp_54732)
  apply abelian_heights_mem_lem_60 ι l T
  have h1 := (isOfFinAddOrder_of_finite (⟨T, hT⟩ : abelianHeightsDef_624 L (abelianHeightsDef_284 L β hβ) (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l))))
  have hk := h1.addOrderOf_pos
  have core_arithmetic_exists_lem_758 := addOrderOf_nsmul_eq_zero (⟨T, hT⟩ : abelianHeightsDef_624 L (abelianHeightsDef_284 L β hβ) (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)))
  have h3 : (addOrderOf (⟨T, hT⟩ : abelianHeightsDef_624 L (abelianHeightsDef_284 L β hβ) (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)))) • T = 0 := by
    have := congrArg Subtype.val core_arithmetic_exists_lem_758; simpa using this
  exact (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hk, h3⟩).addOrderOf_pos.ne'

theorem abelian_heights_mem_lem_118 (h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : β ∈ algebraicClosure ℚ ℂ := by
  rw [← abelian_heights_iff_lem_4]
  exact ((matrix_linear_eq_lem_728 L β h_step_hyp_54732).tower_top (A := ℚ)).isAlgebraic

theorem abelian_heights_mem_lem_12 (hβ : β ≠ 0) (h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (CoreArithmeticNs2748 l).toAffine.Point) :
    val_exists_lem (ι l) L hf β h_step_hyp_54732 (injDef_44 ι l Q) ∈ (injDef_44 ι l).range := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, hsurj⟩ := surj_iff_lem_10 (ι l) L hf
  set L' := abelianHeightsDef_284 L β hβ with hL'
  have h_finrank_le_hyp_46 := poly_le_lem_22 L β hβ h_step_hyp_54732
  have := abelian_heights_finite_lem_2 (ι l) L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46
  have hA : ∀ R ∈ (injDef_44 ι l).range, wittSubspaceDef_1026 R ∈ algebraicClosure ℚ ℂ ∧
      AbelianHeightsNs446.V.absDef_186 R ∈ algebraicClosure ℚ ℂ := fun R hR => by
    obtain ⟨a, b⟩ := abelian_heights_prop_lem_388 ι l R hR
    exact ⟨(abelian_heights_iff_lem_4 _).mp a, (abelian_heights_iff_lem_4 _).mp b⟩
  have h_mem_hyp_258 := abelian_heights_mem_lem_72 ι l L hf β hβ h_step_hyp_54732
  have h_le_hyp_6160 := abelian_heights_mem_lem_118 L β h_step_hyp_54732
  have h_step_hyp_61688 : polynomial_rings_le_lem_2 (ι l) ∈ algebraicClosure ℚ ℂ := by
    simp only [polynomial_rings_le_lem_2]; exact neg_mem (add_mem (one_mem _) ((abelian_heights_iff_lem_4 _).mp (abelian_heights_eq_lem_978 ι l)))
  have hP : injDef_44 ι l Q ∈ (injDef_44 ι l).range := ⟨Q, rfl⟩
  obtain ⟨z, hz⟩ := hsurj (injDef_44 ι l Q)
  rw [← hz, abelian_heights_eq_lem_1132]
  by_cases h_step_hyp_50928 : z ∈ L'.lattice
  · rw [(det_exists_lem_30 _).mpr ((abelian_heights_iff_lem_6 L β hβ z).mp h_step_hyp_50928)]; exact ⟨0, map_zero _⟩
  have h_mem_hyp_3538 : z ∉ L.lattice := fun h => h_step_hyp_50928 (h_finrank_le_hyp_46 h)
  have h_step_hyp_26708 : β * z ∉ L.lattice := fun h => h_step_hyp_50928 ((abelian_heights_iff_lem_6 L β hβ z).mpr h)
  obtain ⟨h2, e2⟩ := abelian_heights_eq_lem_126 (ι l) L det_exists_lem_30 (β * z) h_step_hyp_26708
  rw [e2]
  rw [← hz] at hP
  have h_step_hyp_50318 : ∀ T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)),
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)) z + T ∈ (injDef_44 ι l).range :=
    fun T hT => add_mem hP (h_mem_hyp_258 T hT)
  apply abelian_heights_mem_lem_82
  · rw [abelian_heights_iff_lem_4]
    have e := sum_mem_lem_1226 (ι l) L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46 z h_step_hyp_50928
    have ex : abelianHeightsDef_238 L (polynomial_rings_le_lem_2 (ι l)) (β * z) = β⁻¹ ^ 2 * (PeriodPair.weierstrassP L' z - polynomial_rings_le_lem_2 (ι l) / 3) +
        β⁻¹ ^ 2 * (polynomial_rings_le_lem_2 (ι l) / 3) - polynomial_rings_le_lem_2 (ι l) / 3 := by
      simp only [abelianHeightsDef_238]; rw [abelian_heights_eq_lem_2170 L β hβ z, ← hL']; ring
    rw [ex, e]
    have h3 : (3 : ℂ) ∈ algebraicClosure ℚ ℂ := by
      have : (3 : ℂ) = algebraMap ℚ ℂ 3 := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    refine sub_mem (add_mem (mul_mem (pow_mem (inv_mem h_le_hyp_6160) 2) (add_mem (hA _ hP).1
      (sum_mem fun T hT => sub_mem (hA _ (h_step_hyp_50318 T ?_)).1 (hA _ (h_mem_hyp_258 T ?_)).1)))
      (mul_mem (pow_mem (inv_mem h_le_hyp_6160) 2) (div_mem h_step_hyp_61688 h3))) (div_mem h_step_hyp_61688 h3)
    · rw [abelian_heights_iff_lem_188] at hT; exact hT.1
    · rw [abelian_heights_iff_lem_188] at hT; exact hT.1
  · rw [abelian_heights_iff_lem_4]
    have e := sum_mem_lem_594 (ι l) L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46 z h_step_hyp_50928
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at e
    have mvpolyPolyMvpolyDef_202 : derivDef_122 L (β * z) = β⁻¹ ^ 3 * derivDef_122 L' z := by
      simp only [derivDef_122]; rw [deriv_eq_lem_342 L β hβ z, ← hL']; ring
    rw [mvpolyPolyMvpolyDef_202, e]
    refine mul_mem (pow_mem (inv_mem h_le_hyp_6160) 3) (sum_mem fun T hT => (hA _ (h_step_hyp_50318 T ?_)).2)
    simpa using hT

def abelianHeightsDef_562 (hβ : β ≠ 0) (h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (CoreArithmeticNs2748 l).toAffine.Point →+ (CoreArithmeticNs2748 l).toAffine.Point :=
  AddMonoidHom.mk' (fun Q => (abelian_heights_mem_lem_12 ι l L hf β hβ h_step_hyp_54732 Q).choose) (by
    intro P Q
    apply inj_exists_lem_36 ι l
    have h1 := (abelian_heights_mem_lem_12 ι l L hf β hβ h_step_hyp_54732 (P + Q)).choose_spec
    have h2 := (abelian_heights_mem_lem_12 ι l L hf β hβ h_step_hyp_54732 P).choose_spec
    have h3 := (abelian_heights_mem_lem_12 ι l L hf β hβ h_step_hyp_54732 Q).choose_spec
    calc _ = val_exists_lem (ι l) L hf β h_step_hyp_54732 (injDef_44 ι l (P + Q)) := h1
      _ = val_exists_lem (ι l) L hf β h_step_hyp_54732 (injDef_44 ι l P) + val_exists_lem (ι l) L hf β h_step_hyp_54732 (injDef_44 ι l Q) := by
          rw [map_add, map_add]
      _ = injDef_44 ι l (abelian_heights_mem_lem_12 ι l L hf β hβ h_step_hyp_54732 P).choose +
          injDef_44 ι l (abelian_heights_mem_lem_12 ι l L hf β hβ h_step_hyp_54732 Q).choose := congrArg₂ (· + ·) h2.symm h3.symm
      _ = _ := (map_add _ _ _).symm)

theorem abelian_heights_eq_lem_610 (hβ : β ≠ 0) (h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (CoreArithmeticNs2748 l).toAffine.Point) :
    injDef_44 ι l (abelianHeightsDef_562 ι l L hf β hβ h_step_hyp_54732 Q) = val_exists_lem (ι l) L hf β h_step_hyp_54732 (injDef_44 ι l Q) :=
  (abelian_heights_mem_lem_12 ι l L hf β hβ h_step_hyp_54732 Q).choose_spec

end IsNcardAbsExistsPred24

section h_step_hyp_56882

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

theorem abs_eq_lem_340 (T : (CoreArithmeticNs2748 l).toAffine.Point) : wittSubspaceDef_1026 (injDef_44 ι l T) = ι (wittSubspaceDef_1026 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · show wittSubspaceDef_1026 (injDef_44 ι l 0) = ι 0; rw [map_zero, map_zero]; rfl
  · obtain ⟨h', e⟩ := abelian_heights_eq_lem_1794 ι l x y h
    rw [e]; rfl

theorem abelian_heights_eq_lem_2502 (c : AlgebraicClosure K) : (f (ι l)).eval (ι c) = ι ((f l).eval c) := by
  rw [deriv_eq_lem_446, deriv_eq_lem_446]; simp

theorem mvpoly_poly_eq_lem_856 (c : AlgebraicClosure K) :
    (derivative (f (ι l))).eval (ι c) = ι ((derivative (f l)).eval c) := by
  rw [deriv_eq_lem_626, deriv_eq_lem_626]; simp [map_ofNat]

end h_step_hyp_56882

section h_step_hyp_62118

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : polyDef_8 L (polynomial_rings_le_lem_2 (ι l)) = f (ι l)) (β : ℂ) (hβ : β ≠ 0)
  (h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)

def abelianHeightsDef_10 : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point :=
  (abelianHeightsDef_624 L (abelianHeightsDef_284 L β hβ) (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l))).comap (injDef_44 ι l)

include hf h_step_hyp_54732 in
theorem abelian_heights_eq_lem_2864 : Finite (abelianHeightsDef_10 ι l L β hβ) := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := surj_iff_lem_10 (ι l) L hf
  have := abelian_heights_finite_lem_2 (ι l) L (abelianHeightsDef_284 L β hβ) matrix_linear_le_lem_250 det_exists_lem_30 (poly_le_lem_22 L β hβ h_step_hyp_54732)
  exact Finite.of_injective (fun T : abelianHeightsDef_10 ι l L β hβ =>
    (⟨injDef_44 ι l T, T.2⟩ : abelianHeightsDef_624 L (abelianHeightsDef_284 L β hβ) (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l))))
    (fun a b h => Subtype.ext (inj_exists_lem_36 ι l (congrArg Subtype.val h)))

def abelianHeightsDef_332 : AlgebraicClosure K := (abelian_heights_exists_lem_118 ι β ((abelian_heights_iff_lem_4 β).mpr (abelian_heights_mem_lem_118 L β h_step_hyp_54732))).choose

theorem abelian_heights_eq_lem_1222 : ι (abelianHeightsDef_332 ι L β h_step_hyp_54732) = β :=
  (abelian_heights_exists_lem_118 ι β ((abelian_heights_iff_lem_4 β).mpr (abelian_heights_mem_lem_118 L β h_step_hyp_54732))).choose_spec

def IsFinrankSubmoduleAbsLePred [Finite (abelianHeightsDef_10 ι l L β hβ)] : RatFunc (AlgebraicClosure K) :=
  algebraMap _ (RatFunc (AlgebraicClosure K)) ((abelianHeightsDef_332 ι L β h_step_hyp_54732)⁻¹ ^ 2) *
    (AbelianHeightsNs446.V.zmodDef_102 l (abelianHeightsDef_10 ι l L β hβ) + algebraMap _ (RatFunc (AlgebraicClosure K)) (polynomial_rings_le_lem_2 l / 3)) -
      algebraMap _ (RatFunc (AlgebraicClosure K)) (polynomial_rings_le_lem_2 l / 3)

def IsSchemesCurvesEqPred226 [Finite (abelianHeightsDef_10 ι l L β hβ)] : (AlgebraicClosure K)[X] :=
  ∏ T ∈ (abelian_heights_finite_lem_8 l (abelianHeightsDef_10 ι l L β hβ)).toFinset, (X - C (wittSubspaceDef_1026 T))

theorem sum_mem_lem_1816 [Finite (abelianHeightsDef_10 ι l L β hβ)]
    [Finite (abelianHeightsDef_624 L (abelianHeightsDef_284 L β hβ) (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)))]
    (h_mem_hyp_258 : ∀ T ∈ abelianHeightsDef_624 L (abelianHeightsDef_284 L β hβ) (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)), T ∈ (injDef_44 ι l).range)
    (g : (CoreArithmeticNs2748 (ι l)).toAffine.Point → ℂ) :
    ∑ T ∈ (abelian_heights_finite_lem_8 (ι l) (abelianHeightsDef_624 L (abelianHeightsDef_284 L β hβ) (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)))).toFinset, g T =
      ∑ T ∈ (abelian_heights_finite_lem_8 l (abelianHeightsDef_10 ι l L β hβ)).toFinset, g (injDef_44 ι l T) := by
  symm
  apply Finset.sum_bij (fun T _ => injDef_44 ι l T)
  · intro T hT
    rw [abelian_heights_iff_lem_188] at hT ⊢
    refine ⟨hT.1, fun h0 => hT.2 (inj_exists_lem_36 ι l (by rw [h0, map_zero]))⟩
  · intro a _ b _ h; exact inj_exists_lem_36 ι l h
  · intro T hT
    rw [abelian_heights_iff_lem_188] at hT
    obtain ⟨T', rfl⟩ := h_mem_hyp_258 T hT.1
    refine ⟨T', ?_, rfl⟩
    rw [abelian_heights_iff_lem_188]
    refine ⟨hT.1, fun h0 => hT.2 (by rw [h0, map_zero])⟩
  · intro _ _; rfl

theorem abelian_heights_exists_lem_174 [Finite (abelianHeightsDef_10 ι l L β hβ)] (x y : AlgebraicClosure K)
    (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y)
    (hb : ((IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732).denom * IsSchemesCurvesEqPred226 ι l L β hβ).eval x ≠ 0) :
    ∃ (y' : AlgebraicClosure K) (h' : (CoreArithmeticNs2748 l).toAffine.Nonsingular
      (((IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732).num * IsSchemesCurvesEqPred226 ι l L β hβ).eval x /
        ((IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732).denom * IsSchemesCurvesEqPred226 ι l L β hβ).eval x) y'),
      abelianHeightsDef_562 ι l L hf β hβ h_step_hyp_54732 (.some x y h) = .some _ _ h' := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, hsurj⟩ := surj_iff_lem_10 (ι l) L hf
  set L' := abelianHeightsDef_284 L β hβ with hL'
  have h_finrank_le_hyp_46 := poly_le_lem_22 L β hβ h_step_hyp_54732
  have := abelian_heights_finite_lem_2 (ι l) L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46
  set MatrixLinearNs774 := abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)) with h_mem_hyp_1704
  have h_mem_hyp_258 := abelian_heights_mem_lem_72 ι l L hf β hβ h_step_hyp_54732
  rw [eval_mul] at hb
  obtain ⟨hdx, h_coeff_ne_zero_hyp_14⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨h1, e1⟩ := abelian_heights_eq_lem_1794 ι l x y h
  obtain ⟨z, hz⟩ := hsurj (injDef_44 ι l (.some x y h))
  have h_mem_hyp_3538 : z ∉ L.lattice := by
    intro hm
    rw [(det_exists_lem_30 z).mpr hm, e1] at hz
    cases hz
  obtain ⟨h_eq_hyp_8490, h_step_hyp_50370⟩ := abelian_heights_eq_lem_126 (ι l) L det_exists_lem_30 z h_mem_hyp_3538
  have hxz : abelianHeightsDef_238 L (polynomial_rings_le_lem_2 (ι l)) z = ι x := by
    have := hz; rw [e1, h_step_hyp_50370] at this; simp only [Point.some.injEq] at this; exact this.1
  have h_step_hyp_50928 : z ∉ L'.lattice := by
    intro hm
    apply h_coeff_ne_zero_hyp_14
    rw [IsSchemesCurvesEqPred226, eval_prod]
    apply Finset.prod_eq_zero (i := Point.some x y h)
    · rw [abelian_heights_iff_lem_188]
      refine ⟨?_, fun h0 => by cases h0⟩
      show injDef_44 ι l (.some x y h) ∈ MatrixLinearNs774
      rw [← hz]; exact (abelian_heights_iff_lem_44 (ι l) L L' matrix_linear_le_lem_250 _).mpr ⟨z, hm, rfl⟩
    · simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have h_step_hyp_26708 : β * z ∉ L.lattice := fun hm => h_step_hyp_50928 ((abelian_heights_iff_lem_6 L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := abelian_heights_eq_lem_126 (ι l) L det_exists_lem_30 (β * z) h_step_hyp_26708
  have hspec := abelian_heights_eq_lem_610 ι l L hf β hβ h_step_hyp_54732 (.some x y h)
  rw [← hz, abelian_heights_eq_lem_1132, e2] at hspec
  have h_eq_hyp_322 : ∀ T ∈ (abelian_heights_finite_lem_8 l (abelianHeightsDef_10 ι l L β hβ)).toFinset,
      x - algebraMap (AlgebraicClosure K) (AlgebraicClosure K) (wittSubspaceDef_1026 T) ≠ 0 := by
    rw [IsSchemesCurvesEqPred226, eval_prod, Finset.prod_ne_zero_iff] at h_coeff_ne_zero_hyp_14
    intro T hT
    have := h_coeff_ne_zero_hyp_14 T hT
    simpa using this
  have h_mem_hyp_2440 := deriv_sum_mem_lem_10 l (abelianHeightsDef_10 ι l L β hβ) x h_eq_hyp_322
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_mem_hyp_2440
  have h_eq_hyp_3876 := h_mem_hyp_2440.abelian_heights_eq_lem_30.1
  obtain ⟨p, q, hq, h_step_hyp_14060, core_arithmetic_eq_lem_15176, -⟩ := h_mem_hyp_2440
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; simp at hq
  set h_eq_hyp_2962 := abelianHeightsDef_332 ι L β h_step_hyp_54732 with h_deg_le_hyp_2
  have h_step_hyp_36754 : IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732 = algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K))
      (C (h_eq_hyp_2962⁻¹ ^ 2) * (p + C (polynomial_rings_le_lem_2 l / 3) * q) - C (polynomial_rings_le_lem_2 l / 3) * q) /
        algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K)) q := by
    rw [IsFinrankSubmoduleAbsLePred, h_step_hyp_14060]
    have := abelian_heights_ne_zero_lem_356 polynomial_rings_eq_lem_1442
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have h_eq_hyp_6288 := abelian_heights_eq_lem_3124 (RingHom.id (AlgebraicClosure K)) x
    (C (h_eq_hyp_2962⁻¹ ^ 2) * (p + C (polynomial_rings_le_lem_2 l / 3) * q) - C (polynomial_rings_le_lem_2 l / 3) * q) q hq
  rw [← h_step_hyp_36754] at h_eq_hyp_6288
  have hab : ((IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732).num * IsSchemesCurvesEqPred226 ι l L β hβ).eval x /
      ((IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732).denom * IsSchemesCurvesEqPred226 ι l L β hβ).eval x = h_eq_hyp_2962⁻¹ ^ 2 *
        (RatFunc.eval (RingHom.id _) x (AbelianHeightsNs446.V.zmodDef_102 l (abelianHeightsDef_10 ι l L β hβ)) + polynomial_rings_le_lem_2 l / 3) - polynomial_rings_le_lem_2 l / 3 := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ h_coeff_ne_zero_hyp_14]
    have matrix_linear_eq_lem_9940 : RatFunc.eval (RingHom.id _) x (IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732) =
        (IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732).num.eval x / (IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732).denom.eval x := rfl
    rw [← matrix_linear_eq_lem_9940, h_eq_hyp_6288, h_eq_hyp_3876, core_arithmetic_eq_lem_15176]
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at hq ⊢
    field_simp
  have hSC : ∀ T ∈ MatrixLinearNs774, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)) z ≠ AbelianHeightsNs446.V.complexAnalyticDef_134 (ι l) ℂ T := by
    intro T hT he
    rw [abs_lt_lem_554] at he
    obtain ⟨w, hw, rfl⟩ := (abelian_heights_iff_lem_44 (ι l) L L' matrix_linear_le_lem_250 T).mp hT
    have := (abelian_heights_iff_lem_36 (ι l) L matrix_linear_le_lem_250 det_exists_lem_30 z w).mp he
    exact h_step_hyp_50928 (by have h3 := L'.lattice.add_mem (h_finrank_le_hyp_46 this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, h_eq_hyp_2776⟩ := matrixLinearDef_604 (ι l) MatrixLinearNs774 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)) z) hSC
  have h_eq_hyp_8472 := deriv_sum_mem_lem_10 (ι l) MatrixLinearNs774 (wittSubspaceDef_1026 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)) z)) (fun T hT => (h_eq_hyp_2776 T hT).1)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_eq_hyp_8472
  have h_eq_hyp_8762 := h_eq_hyp_8472.abelian_heights_eq_lem_30.1
  have ha := (abelian_heights_eq_lem_3048 (ι l) L L' hf h_finrank_le_hyp_46).2 z h_step_hyp_50928
  rw [← (abelian_heights_eq_lem_698 (ι l) L det_exists_lem_30 z h_mem_hyp_3538).1, h_eq_hyp_8762] at ha
  rw [(abelian_heights_eq_lem_698 (ι l) L det_exists_lem_30 z h_mem_hyp_3538).1, hxz] at ha
  rw [sum_mem_lem_1816 ι l L β hβ h_mem_hyp_258] at ha
  simp only [abs_eq_lem_340, mvpoly_poly_eq_lem_856, abelian_heights_eq_lem_2502] at ha
  have h_step_hyp_21112 : abelianHeightsDef_238 L (polynomial_rings_le_lem_2 (ι l)) (β * z) = ι (h_eq_hyp_2962⁻¹ ^ 2 *
      (RatFunc.eval (RingHom.id _) x (AbelianHeightsNs446.V.zmodDef_102 l (abelianHeightsDef_10 ι l L β hβ)) + polynomial_rings_le_lem_2 l / 3) - polynomial_rings_le_lem_2 l / 3) := by
    rw [h_eq_hyp_3876]
    simp only [map_sub, map_mul, map_add, map_pow, map_inv₀, map_div₀, map_sum, map_ofNat]
    rw [h_deg_le_hyp_2, abelian_heights_eq_lem_1222 ι L β h_step_hyp_54732]
    have matrix_linear_eq_lem_662 : ι (polynomial_rings_le_lem_2 l) = polynomial_rings_le_lem_2 (ι l) := by simp [polynomial_rings_le_lem_2]
    rw [matrix_linear_eq_lem_662]
    simp only [abelianHeightsDef_238]
    rw [abelian_heights_eq_lem_2170 L β hβ z, ← hL']
    rw [show PeriodPair.weierstrassP L' z = (PeriodPair.weierstrassP L' z - polynomial_rings_le_lem_2 (ι l) / 3) + polynomial_rings_le_lem_2 (ι l) / 3
      by ring, ha]
    try ring
  rcases hQ : abelianHeightsDef_562 ι l L hf β hβ h_step_hyp_54732 (.some x y h) with _ | ⟨x₀, y₀, h₀⟩
  · rw [hQ] at hspec
    change injDef_44 ι l 0 = _ at hspec
    rw [map_zero] at hspec
    cases hspec
  · rw [hQ] at hspec
    obtain ⟨h₀', e₀⟩ := abelian_heights_eq_lem_1794 ι l x₀ y₀ h₀
    rw [e₀] at hspec
    simp only [Point.some.injEq] at hspec
    have hx0 : x₀ = ((IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732).num * IsSchemesCurvesEqPred226 ι l L β hβ).eval x /
        ((IsFinrankSubmoduleAbsLePred ι l L β hβ h_step_hyp_54732).denom * IsSchemesCurvesEqPred226 ι l L β hβ).eval x := by
      apply ι.injective
      rw [hspec.1, h_step_hyp_21112, hab]
    subst hx0
    exact ⟨y₀, h₀, rfl⟩

theorem abelian_heights_exists_lem_136 (h_le_hyp_8284 : ∀ n : ℤ, β ≠ n) (n : ℤ) :
    ∃ P, abelianHeightsDef_562 ι l L hf β hβ h_step_hyp_54732 P ≠ n • P := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, hsurj⟩ := surj_iff_lem_10 (ι l) L hf
  have hm1 : (β - n) * L.ω₁ ∈ L.lattice := by
    rw [sub_mul]
    refine sub_mem (h_step_hyp_54732 _ L.ω₁_mem_lattice) ?_
    rw [← zsmul_eq_mul]; exact L.lattice.smul_mem n L.ω₁_mem_lattice
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hm1
  have h_eq_hyp_1056 : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at hab
    rcases mul_eq_zero.mp hab.symm with h | h
    · exact h_le_hyp_8284 n (by linear_combination h)
    · exact matrix_linear_ne_zero_lem_44 L h
  set p : ℕ := a.natAbs + b.natAbs + 1 with hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  set w := L.ω₁ / p with hw
  have h_finrank_le_hyp_36 : (β - n) * w ∉ L.lattice := by
    intro hm
    obtain ⟨a', b', h'⟩ := PeriodPair.mem_lattice.mp hm
    have e : ((a - p * a' : ℤ) : ℂ) * L.ω₁ + ((b - p * b' : ℤ) : ℂ) * L.ω₂ = 0 := by
      have : (p : ℂ) * ((β - n) * w) = (β - n) * L.ω₁ := by rw [hw]; field_simp
      push_cast
      linear_combination hab - this - (p : ℂ) * h'
    obtain ⟨matrix_linear_eq_lem_13958, artin_galois_le_lem_2990⟩ := matrix_linear_eq_zero_lem_646 L _ _ e
    have ha : a.natAbs = p * a'.natAbs := by
      rw [show a = p * a' by omega, Int.natAbs_mul]; simp
    have hb : b.natAbs = p * b'.natAbs := by
      rw [show b = p * b' by omega, Int.natAbs_mul]; simp
    have ha' : a'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ a.natAbs := ha ▸ h1
      have h3 : a.natAbs < p := by rw [hp]; omega
      omega
    have hb' : b'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ b.natAbs := hb ▸ h1
      have h3 : b.natAbs < p := by rw [hp]; omega
      omega
    apply h_eq_hyp_1056
    exact ⟨Int.natAbs_eq_zero.mp (by rw [ha, ha', mul_zero]),
      Int.natAbs_eq_zero.mp (by rw [hb, hb', mul_zero])⟩
  have h_step_hyp_50694 : p • abelianHeightsDef_532 L (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)) w = 0 := by
    have := map_nsmul (abelianHeightsDef_426 (ι l) L matrix_linear_le_lem_250) p w
    simp only [abelianHeightsDef_426, AddMonoidHom.mk'_apply] at this
    rw [← this, nsmul_eq_mul, hw, mul_div_cancel₀ _ hp0]
    exact (det_exists_lem_30 _).mpr L.ω₁_mem_lattice
  have h_step_hyp_30152 : addOrderOf (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 (ι l)) (CoreArithmeticNs2748 (ι l)) w) ≠ 0 :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, by omega, h_step_hyp_50694⟩).addOrderOf_pos.ne'
  obtain ⟨MatrixLinearSpanNs2, hPK⟩ := abelian_heights_mem_lem_60 ι l _ h_step_hyp_30152
  refine ⟨MatrixLinearSpanNs2, fun heq => h_finrank_le_hyp_36 ?_⟩
  have h2 := congrArg (injDef_44 ι l) heq
  rw [abelian_heights_eq_lem_610, hPK, map_zsmul, hPK, abelian_heights_eq_lem_1132] at h2
  have h3 := map_zsmul (abelianHeightsDef_426 (ι l) L matrix_linear_le_lem_250) n w
  simp only [abelianHeightsDef_426, AddMonoidHom.mk'_apply] at h3
  rw [← h3, zsmul_eq_mul, abelian_heights_iff_lem_36 (ι l) L matrix_linear_le_lem_250 det_exists_lem_30] at h2
  rw [sub_mul]; exact h2

end h_step_hyp_62118

section h_step_hyp_28502

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem abelian_heights_eq_lem_2192 (l : AlgebraicClosure K)
    (ConvexMeasureNs1758 : WeierstrassCurve.VariableChange (AlgebraicClosure K))
    (h_step_hyp_35444 : ConvexMeasureNs1758 • W.baseChange (AlgebraicClosure K) = CoreArithmeticNs2748 l) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) :
    ∃ fr : F.Frame W, fr.lam = l := by
  set u : AlgebraicClosure K := (ConvexMeasureNs1758.u : AlgebraicClosure K) with hu
  have hu0 : u ≠ 0 := ConvexMeasureNs1758.u.ne_zero
  set r := ConvexMeasureNs1758.r with hr
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  have E2 := congrArg WeierstrassCurve.b₂ h_step_hyp_35444
  have CoreArithmeticNs2568 := congrArg WeierstrassCurve.b₄ h_step_hyp_35444
  have E6 := congrArg WeierstrassCurve.b₆ h_step_hyp_35444
  rw [WeierstrassCurve.variableChange_b₂] at E2
  rw [WeierstrassCurve.variableChange_b₄] at CoreArithmeticNs2568
  rw [WeierstrassCurve.variableChange_b₆] at E6
  have artinGaloisDef_500 : (CoreArithmeticNs2748 l).b₂ = 4 * polynomial_rings_le_lem_2 l := by simp [WeierstrassCurve.b₂, CoreArithmeticNs2748]
  have h_eq_hyp_5154 : (CoreArithmeticNs2748 l).b₄ = 2 * l := by simp [WeierstrassCurve.b₄, CoreArithmeticNs2748]
  have h_eq_zero_hyp_140 : (CoreArithmeticNs2748 l).b₆ = 0 := by simp [WeierstrassCurve.b₆, CoreArithmeticNs2748]
  rw [artinGaloisDef_500] at E2
  rw [h_eq_hyp_5154] at CoreArithmeticNs2568
  rw [h_eq_zero_hyp_140] at E6
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, Units.val_inv_eq_inv_val] at E2 CoreArithmeticNs2568 E6
  rw [← hu, ← hr, ← hφ] at E2 CoreArithmeticNs2568 E6
  have val_fld_2436 : φ W.b₂ = 4 * polynomial_rings_le_lem_2 l * u ^ 2 - 12 * r := by
    field_simp at E2; linear_combination E2
  have val_fld_3474 : φ W.b₄ = 2 * l * u ^ 4 - r * φ W.b₂ - 6 * r ^ 2 := by
    field_simp at CoreArithmeticNs2568; linear_combination CoreArithmeticNs2568
  have h_eq_hyp_5020 : φ W.b₆ = -(2 * r * φ W.b₄ + r ^ 2 * φ W.b₂ + 4 * r ^ 3) := by
    field_simp at E6; linear_combination E6
  have root : ∀ ρ : AlgebraicClosure K, ρ * (ρ - 1) * (ρ - l) = 0 →
      4 * (r + u ^ 2 * ρ) ^ 3 + φ W.b₂ * (r + u ^ 2 * ρ) ^ 2 + 2 * φ W.b₄ * (r + u ^ 2 * ρ) +
        φ W.b₆ = 0 := by
    intro ρ hρ
    rw [h_eq_hyp_5020, val_fld_3474, val_fld_2436]
    simp only [polynomial_rings_le_lem_2]
    linear_combination (4 * u ^ 6) * hρ
  let e : Fin 3 → AlgebraicClosure K := ![r + u ^ 2 * 0, r + u ^ 2 * 1, r + u ^ 2 * l]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0 := by
    intro i
    simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow,
      aeval_C, aeval_X, map_ofNat]
    fin_cases i
    · exact root 0 (by ring)
    · exact root 1 (by ring)
    · exact root l (by ring)
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hij ⊢
    all_goals first
      | rfl
      | exact absurd (by linear_combination hij) hu2
      | exact absurd (by linear_combination -hij) hu2
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 h_ne_zero_hyp_608)
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 h_ne_zero_hyp_608)
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 (sub_ne_zero.mpr val_fld_1682))
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 (sub_ne_zero.mpr val_fld_1682))
  refine ⟨⟨e, u, witt_subspace_prop_of_mvpoly_poly_lem_138, hinj, by simp [e]⟩, ?_⟩
  simp only [F.Frame.lam, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem abelian_heights_prop_lem_156 (fr : F.Frame W)
    (ψ : (CoreArithmeticNs2748 fr.lam).toAffine.Point →+ (CoreArithmeticNs2748 fr.lam).toAffine.Point)
    (hn : ∀ n : ℤ, ∃ P, ψ P ≠ n • P) (a b : (AlgebraicClosure K)[X]) (polynomial_rings_eq_lem_496 : b ≠ 0)
    (hx : ∀ (x y : AlgebraicClosure K) (h : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular x y), b.eval x ≠ 0 →
      ∃ (y' : AlgebraicClosure K) (h' : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (a.eval x / b.eval x) y'),
        ψ (.some x y h) = .some _ _ h') : IsAbelianHeightsExistsPred60 W := by
  obtain ⟨hns, matrix_linear_le_lem_250, hbij⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_3244 K W fr
  set e := AddEquiv.ofBijective (AddMonoidHom.mk' fr.IsConvexMeasureExistsPred2 matrix_linear_le_lem_250) hbij with he
  have matrix_linear_exists_lem_288 : ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
      e (.some x y h) = .some (fr.X x) (fr.Y x y) (hns x y h) := by
    intro x y h
    change fr.IsConvexMeasureExistsPred2 (.some x y h) = _
    classical
    show (if h' : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (CoreArithmeticNs2748 fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (hns x y h)]
  have hom : fr.artinGaloisDef_26 ≠ 0 := by
    rw [F.Frame.artinGaloisDef_26]; exact AbelianHeightsNs446.C.AbelianHeightsNs270.abelian_heights_ne_zero_lem_166 fr
  set σ : (AlgebraicClosure K)[X] := C fr.artinGaloisDef_26⁻¹ * (X - C (fr.e 0)) with hσ
  have h_step_hyp_32424 : ∀ x, σ.eval x = fr.X x := by
    intro x; simp only [hσ, eval_mul, eval_C, eval_sub, eval_X, F.Frame.X]; ring
  refine ⟨e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom), ?_, ?_⟩
  · intro n
    obtain ⟨P, hP⟩ := hn n
    refine ⟨e.symm P, fun h => hP ?_⟩
    have := congrArg e h
    simpa [map_zsmul] using this
  · refine ⟨C fr.artinGaloisDef_26 * a.comp σ + C (fr.e 0) * b.comp σ, b.comp σ, ?_, ?_⟩
    · intro h0
      rw [Polynomial.comp_eq_zero_iff] at h0
      rcases h0 with h0 | ⟨-, h0⟩
      · exact polynomial_rings_eq_lem_496 h0
      · have := congrArg natDegree h0
        rw [hσ, natDegree_C, natDegree_C_mul (inv_ne_zero hom), natDegree_X_sub_C] at this
        exact one_ne_zero this
    · intro x y h hbx
      rw [eval_comp, h_step_hyp_32424] at hbx
      obtain ⟨y', h', hψ⟩ := hx (fr.X x) (fr.Y x y) (hns x y h) hbx
      set Q := e.symm (.some _ _ h') with hQ
      have h_step_hyp_368 : e Q = .some _ _ h' := by rw [hQ, AddEquiv.apply_symm_apply]
      have hφ : (e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom)) (.some x y h) = Q := by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, matrix_linear_exists_lem_288, hψ, hQ]
      rw [hφ]
      rcases h_step_hyp_2524 : Q with _ | ⟨x₀, y₀, h₀⟩
      · rw [h_step_hyp_2524] at h_step_hyp_368
        change e 0 = _ at h_step_hyp_368
        rw [map_zero] at h_step_hyp_368
        cases h_step_hyp_368
      · rw [h_step_hyp_2524, matrix_linear_exists_lem_288] at h_step_hyp_368
        simp only [Point.some.injEq] at h_step_hyp_368
        have hx0 : x₀ = (C fr.artinGaloisDef_26 * a.comp σ + C (fr.e 0) * b.comp σ).eval x / (b.comp σ).eval x := by
          rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_comp, h_step_hyp_32424]
          have h_step_hyp_61424 : x₀ = fr.artinGaloisDef_26 * fr.X x₀ + fr.e 0 := by
            unfold F.Frame.X; field_simp; ring
          rw [h_step_hyp_61424, h_step_hyp_368.1]
          field_simp
        subst hx0
        exact ⟨y₀, h₀, rfl⟩

end h_step_hyp_28502

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

namespace AbelianHeightsNs446.MatrixLinearNs1640

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

theorem abelian_heights_eq_lem_2526 : AbelianHeightsNs446.MatrixLinearNs1640.U.ArtinGaloisNs1026 := by
  intro K _ _ W _ l h_step_hyp_4362 ι L hf β h_step_hyp_54732 h_le_hyp_8284
  obtain ⟨ConvexMeasureNs1758, h_step_hyp_35444⟩ := h_step_hyp_4362
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := surj_iff_lem_10 (ι l) L hf
  obtain ⟨h_ne_zero_hyp_608, val_fld_1682⟩ := abelian_heights_ne_zero_lem_288 (ι l) L matrix_linear_le_lem_250 det_exists_lem_30
  have h_le_hyp_14200 : l ≠ 0 := fun h => h_ne_zero_hyp_608 (by rw [h, map_zero])
  have h_le_hyp_9356 : l ≠ 1 := fun h => val_fld_1682 (by rw [h, map_one])
  obtain ⟨fr, hfr⟩ := abelian_heights_eq_lem_2192 W l ConvexMeasureNs1758 h_step_hyp_35444 h_le_hyp_14200 h_le_hyp_9356
  subst hfr
  have hβ : β ≠ 0 := by have := h_le_hyp_8284 0; simpa using this
  have := abelian_heights_eq_lem_2864 ι fr.lam L hf β hβ h_step_hyp_54732
  refine abelian_heights_prop_lem_156 W fr (abelianHeightsDef_562 ι fr.lam L hf β hβ h_step_hyp_54732)
    (abelian_heights_exists_lem_136 ι fr.lam L hf β hβ h_step_hyp_54732 h_le_hyp_8284)
    ((IsFinrankSubmoduleAbsLePred ι fr.lam L β hβ h_step_hyp_54732).num * IsSchemesCurvesEqPred226 ι fr.lam L β hβ)
    ((IsFinrankSubmoduleAbsLePred ι fr.lam L β hβ h_step_hyp_54732).denom * IsSchemesCurvesEqPred226 ι fr.lam L β hβ) ?_
    (abelian_heights_exists_lem_174 ι fr.lam L hf β hβ h_step_hyp_54732)
  exact mul_ne_zero (RatFunc.denom_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _))

end AbelianHeightsNs446.MatrixLinearNs1640
