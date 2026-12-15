module

public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.MatrixLinear.MatrixLinearNs1184CombinatoricsGraph2
public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure860Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ArtinGalois1432Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650OverPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace ArtinGaloisNs2108
variable {p m : ℕ}

theorem artin_galois_eq_zero_of_zmod_lem_2 {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) : c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • convexMeasureDef_40 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem artin_galois_eq_lem_3542 {a : IsSubmoduleIffPred42 p m} (h0 : a 0 = 0) (j : ℕ) : coreArithmeticDef_62 (convexMeasureDef_40 0) ⊓ mvpolyPolyDef_42 a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem zmod_eq_lem_462 {a : IsSubmoduleIffPred42 p m} (h0 : a 0 = 0) (ha : IsPrimeIffPred22 a) {j : ℕ} (hj : j ≤ m + 1) :
    coreArithmeticDef_62 (convexMeasureDef_40 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ coreArithmeticDef_62 (convexMeasureDef_40 0) = mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, MatrixLinearNs1184.witt_subspace_eq_zero_lem_4 le_rfl, zero_smul]
  rw [mvpolyPolyDef_42, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ coreArithmeticDef_62 (convexMeasureDef_40 0) ⊓ mvpolyPolyDef_42 a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [artin_galois_eq_lem_3542 h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := artin_galois_eq_zero_of_zmod_lem_2 ha hcb
    rw [mul_comm, ← MatrixLinearNs1184.zmod_iff_lem_46, MatrixLinearNs1184.zmod_iff_lem le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (coreArithmeticDef_62 (convexMeasureDef_40 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j) (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem zmod_prop_lem_8 (a : IsSubmoduleIffPred42 p m) (k : ℕ) :
    (mvpolyPolyMvpolyDef_18 ((p : ZMod (p ^ (m + 1))) ^ k • a)).IsAbsEqPred2 (m + 1) ((p : WittSubspaceNs46 p) ^ k • mvpolyPolyMvpolyDef_18 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : WittSubspaceNs46 p) = ((p ^ (m + 1) : ℕ) : WittSubspaceNs46 p) * (n / p ^ (m + 1) : ℕ) + (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : WittSubspaceNs46 p) ^ k * ((a l).val : WittSubspaceNs46 p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : WittSubspaceNs46 p), ?_⟩
  simp only [mvpolyPolyMvpolyDef_18, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast, ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

theorem witt_subspace_eq_lem_2754 {b : IsSubmoduleIffPred42 p m} (hb : b 0 = 0) (D : ℕ) :
    X.tensorPower D (wittSubspaceDef_346 D [(b, 1)]) = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + b)) := by
  have h1 : Units.mk0 (1 : AlgClosureLoc6 p) one_ne_zero = 1 := Units.ext rfl
  have hr : wittSubspaceDef_1002 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (AlgClosureLoc6 p) p D).symm
  simp only [wittSubspaceDef_346, List.map_cons, List.map_nil, hr, MatrixLinearNs850.tensorPower, MatrixLinearNs850.convexMeasureDef_860, List.prod_cons, List.prod_nil, mul_one]
  rw [MatrixLinearNs850.artinGaloisDef_1432, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.matrix_linear_eq_lem_3236 _ (Or.inl (Submodule.fg_span_singleton _)), submodule_eq_lem_302, matrix_linear_eq_lem_12624, Finsupp.single_eq_same, one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem witt_eq_of_prime_lem_20 (hL : CoreArithmeticNs2248) (O : WittSubspaceStruct198 X) {a : IsSubmoduleIffPred42 p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : WittSubspaceNs46 p) ^ k • mvpolyPolyMvpolyDef_18 a) = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with supp_coeff_le_of_mvpoly_poly_lem_80
  have hb : b 0 = 0 := by simp [supp_coeff_le_of_mvpoly_poly_lem_80, h0]
  have hw : (wittTeichmullerDef_2 [(b, (1 : AlgClosureLoc6 p))]).IsAbsEqPred2 (m + 1) ((p : WittSubspaceNs46 p) ^ k • mvpolyPolyMvpolyDef_18 a) := by
    simpa [wittTeichmullerDef_2] using zmod_prop_lem_8 a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : IsPrimeEventuallyPred8 p (fun D => X.tensorPower D (wittSubspaceDef_346 D [(b, 1)])) (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [witt_subspace_eq_lem_2754 hb]; exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end ArtinGaloisNs2108

open ArtinGaloisNs2108 in
theorem artin_galois_eq_lem_3496 : ArtinGaloisNs2108 := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with supp_coeff_le_of_mvpoly_poly_lem_80
  have fg : ∀ v : IsSubmoduleIffPred42 p m, MatrixLinearNs1468 (coreArithmeticDef_62 v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j) ≤ coreArithmeticDef_62 (convexMeasureDef_40 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have lin_indep_submodule_disjoint_exists_lem := artin_galois_eq_lem_3542 h0 j
  refine ⟨MatrixLinearNs850.Over.zeta (X := X) (show MatrixLinearNs2552 1 0 (mvpolyPolyDef_42 a j) from Or.inl ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_72.2 (by simp [h0]))
  have hLE : mvpolyPolyDef_42 a j ⊓ mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (lin_indep_submodule_disjoint_exists_lem ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : mvpolyPolyDef_42 a j ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j) ⊔ coreArithmeticDef_62 (convexMeasureDef_40 0) = coreArithmeticDef_62 (convexMeasureDef_40 0 + b) ⊔ coreArithmeticDef_62 (convexMeasureDef_40 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (convexMeasureDef_40 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) :
          (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) ∈ coreArithmeticDef_62 (convexMeasureDef_40 0 + b) ⊔ coreArithmeticDef_62 (convexMeasureDef_40 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (mvpolyPolyDef_42 a j ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j)) ⊓ coreArithmeticDef_62 (convexMeasureDef_40 0) = mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, lin_indep_submodule_disjoint_exists_lem, sup_bot_eq]
  rw [X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod (mvpolyPolyDef_42 a j) (mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j)) (fg _) (fg _), hLE, X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot, convex_measure_eq_lem_2852,
    X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod (mvpolyPolyDef_42 a j ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j)) (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    witt_eq_of_prime_lem_20 hL O h0, X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod (coreArithmeticDef_62 (convexMeasureDef_40 0 + b)) (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) (fg _) (fg _), hsup, hinf, zmod_eq_lem_462 h0 ha hj]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
