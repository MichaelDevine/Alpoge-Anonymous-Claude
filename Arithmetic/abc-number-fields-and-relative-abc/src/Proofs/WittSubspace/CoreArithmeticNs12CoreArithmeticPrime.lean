import Proofs.WittSubspace.CoreArithmeticNs12AbsEqPred40
import Proofs.CoreArithmetic.CoreArithmeticNs1686CoreArithmeticEq

section

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace CoreArithmeticNs1758

theorem core_arithmetic_prop_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : WittSubspaceAbstractNs p} (huv : u.IsAbsEqPred2 n v)
    (hvw : v.IsAbsEqPred2 n w) : u.IsAbsEqPred2 n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end CoreArithmeticNs1758

theorem core_arithmetic_eq_lem_18170 : CoreArithmeticNs1758 := by
  intro h_step_hyp_59918 h_step_hyp_13242 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := h_step_hyp_13242 p m w hw
  exact (h_step_hyp_59918 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (CoreArithmeticNs1758.core_arithmetic_prop_of_prime_lem_2 huw hc))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace ArtinGaloisNs2108
variable {p m : ℕ}

theorem artin_galois_eq_zero_of_zmod_lem_2 {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) :
    c = 0 := by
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
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [artin_galois_eq_lem_3542 h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := artin_galois_eq_zero_of_zmod_lem_2 ha hcb
    rw [mul_comm, ← MatrixLinearNs1184.zmod_iff_lem_46, MatrixLinearNs1184.zmod_iff_lem le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (coreArithmeticDef_62 (convexMeasureDef_40 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j)
        (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem zmod_prop_lem_8 (a : IsSubmoduleIffPred42 p m) (k : ℕ) :
    (mvpolyPolyMvpolyDef_18 ((p : ZMod (p ^ (m + 1))) ^ k • a)).IsAbsEqPred2 (m + 1) ((p : WittSubspaceNs46 p) ^ k • mvpolyPolyMvpolyDef_18 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : WittSubspaceNs46 p) = ((p ^ (m + 1) : ℕ) : WittSubspaceNs46 p) * (n / p ^ (m + 1) : ℕ) +
      (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : WittSubspaceNs46 p) ^ k * ((a l).val : WittSubspaceNs46 p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : WittSubspaceNs46 p), ?_⟩
  simp only [mvpolyPolyMvpolyDef_18, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast,
      ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

theorem witt_subspace_eq_lem_2754 {b : IsSubmoduleIffPred42 p m} (hb : b 0 = 0) (D : ℕ) :
    X.tensorPower D (wittSubspaceDef_346 D [(b, 1)]) = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + b)) := by
  have h1 : Units.mk0 (1 : AlgClosureLoc6 p) one_ne_zero = 1 := Units.ext rfl
  have hr : wittSubspaceDef_1002 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (AlgClosureLoc6 p) p D).symm
  simp only [wittSubspaceDef_346, List.map_cons, List.map_nil, hr, MatrixLinearNs850.tensorPower, MatrixLinearNs850.convexMeasureDef_860, List.prod_cons,
      List.prod_nil, mul_one]
  rw [MatrixLinearNs850.artinGaloisDef_1432, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.matrix_linear_eq_lem_3236 _ (Or.inl (Submodule.fg_span_singleton _)), submodule_eq_lem_302, matrix_linear_eq_lem_12624, Finsupp.single_eq_same,
        one_smul,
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
    (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have lin_indep_submodule_disjoint_exists_lem := artin_galois_eq_lem_3542 h0 j
  refine ⟨MatrixLinearNs850.Over.zeta (X := X) (show MatrixLinearNs2552 1 0 (mvpolyPolyDef_42 a j) from Or.inl
      ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_72.2 (by simp [h0]))
  have hLE : mvpolyPolyDef_42 a j ⊓ mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (lin_indep_submodule_disjoint_exists_lem ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : mvpolyPolyDef_42 a j ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j) ⊔ coreArithmeticDef_62 (convexMeasureDef_40 0) = coreArithmeticDef_62 (convexMeasureDef_40 0 + b) ⊔ coreArithmeticDef_62 (convexMeasureDef_40 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self (convexMeasureDef_40 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) :
          (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) ∈ coreArithmeticDef_62 (convexMeasureDef_40 0 + b) ⊔ coreArithmeticDef_62 (convexMeasureDef_40 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (mvpolyPolyDef_42 a j ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j)) ⊓ coreArithmeticDef_62 (convexMeasureDef_40 0) =
      mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, lin_indep_submodule_disjoint_exists_lem, sup_bot_eq]
  rw [X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod (mvpolyPolyDef_42 a j) (mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j)) (fg _) (fg _), hLE, X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot, convex_measure_eq_lem_2852,
    X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod (mvpolyPolyDef_42 a j ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1 - j)) (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m))
        (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    witt_eq_of_prime_lem_20 hL O h0, X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod (coreArithmeticDef_62 (convexMeasureDef_40 0 + b)) (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) (fg _) (fg _), hsup, hinf,
        zmod_eq_lem_462 h0 ha hj]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace MatrixLinearNs542

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem witt_subspace_eq_lem_3354 (g : MatrixLinearNs806 p m) (c : WittSubspaceNs46 p) (v : WittSubspaceAbstractNs p) : wittSubspaceDef_1040 g (c • v) =
    c • wittSubspaceDef_1040 g v := by
  unfold wittSubspaceDef_1040
  rw [Finsupp.sum_smul_index (h := fun l x => x • mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 l))) fun _ => zero_smul _ _,
      Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem matrix_linear_eq_lem_1822 (g : MatrixLinearNs806 p m) (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (k : ℕ) : matrix_linear_eq_lem_120 g (mvpolyPolyDef_42 (convexMeasureDef_40 0) k) =
    mvpolyPolyDef_42 (convexMeasureDef_40 0) k := by
  rw [matrix_linear_eq_lem_4340, hg]

theorem matrix_linear_eq_lem_5680 (g : MatrixLinearNs806 p m) (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) : matrix_linear_eq_lem_120 g (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) = coreArithmeticDef_62 (convexMeasureDef_40 0) := by
  rw [coreArithmeticDef_62, submodule_eq_lem_10, Set.image_singleton, hg]

theorem matrix_linear_prop_lem_1304 {g : MatrixLinearNs806 p m} (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (hh : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) {N : CoreArithmeticNs3798 p m}
    (h : MatrixLinearNs2552 1 0 N) : MatrixLinearNs2552 1 0 (matrix_linear_eq_lem_120 g N) := by
  have IsSumEqZeroPred6 := h.matrix_linear_eq_lem_120 g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← matrix_linear_iff_lem_60, hh]
  unfold MatrixLinearNs2552 at IsSumEqZeroPred6 ⊢
  rw [hyp_eq] at IsSumEqZeroPred6
  simp only [MatrixLinearNs370.matrix_linear_exists_lem, mul_one, hg] at IsSumEqZeroPred6
  exact IsSumEqZeroPred6

variable {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

theorem matrix_linear_eq_lem_2908 (g : MatrixLinearNs806 p m) {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ)
    (x : Ω.F) :
    artin_galois_eq_lem_1890 h (X.a g • x) = artin_galois_eq_lem_1890 ((X.act.convex_measure_eq_lem_6806 g).comp h) x :=
  FilteredRingGrading.ext (funext fun _ => rfl)

theorem abs_prop_lem_20 {g : MatrixLinearNs806 p m} (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (hh : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | MatrixLinearNs2552 1 0 N} y) : X.Over {N | MatrixLinearNs2552 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [matrix_linear_eq_lem_2908]
  refine hy M _ _ n fun N hN => ?_
  rw [← matrix_linear_eq_lem_2908, X.matrix_linear_eq_lem_3236 g (MatrixLinearNs2552.abs_eq_lem_368 hN)]
  exact hn _ (matrix_linear_prop_lem_1304 hg hh hN)

end MatrixLinearNs542

open MatrixLinearNs542 in
theorem matrix_linear_eq_lem_9826 : MatrixLinearNs542 := by
  intro p _ m Ω κ X O g v j y core_arithmetic_eq_lem_15176 hg hh hy
  obtain ⟨abs_eq_zero_fld, law⟩ := hy
  refine ⟨abs_prop_lem_20 hg hh abs_eq_zero_fld, ?_⟩
  have off : ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) 0 = 0 := by
    rw [Finsupp.smul_apply, core_arithmetic_eq_lem_15176, _root_.smul_zero]
  have matrixLinearDef_1552 := X.matrix_linear_eq_lem_3236 g (.inl (submodule_eq_lem_286 (convexMeasureDef_40 0) (m + 1 - j)))
  have IsSchemesCurvesNeZeroPred10 := X.matrix_linear_eq_lem_3236 g (.inl (Submodule.fg_span_singleton (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)))
  rw [matrix_linear_eq_lem_1822 g hg] at matrixLinearDef_1552
  rw [matrix_linear_eq_lem_5680 g hg] at IsSchemesCurvesNeZeroPred10
  rw [← witt_subspace_eq_lem_3354, ← O.move g _ off hg hh, ← matrixLinearDef_1552, ← IsSchemesCurvesNeZeroPred10, ← ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, ← ConvexMeasureLatticeNs.convex_measure_eq_lem_5054,
      ← ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, law]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

section

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

private theorem witt_subspace_eq_lem_1864 (c s : WittSubspaceNs46 p) (v : WittSubspaceAbstractNs p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem witt_subspace_prop_lem_628 {a : ℕ} (ha : a ≠ 0) {N : CoreArithmeticNs3798 p m} (hN : N.FG) (h : N ≤ coreArithmeticDef_62 (convexMeasureDef_40 0)) :
    (X.matrixLinearDef_216 a).WittSubspacePointsNs4 (X.ζ N) := by
  have IsMvpolyPolySuppLePred16 := MatrixLinearLatticeNs.supp_eq_lem_22 (N := N) (N' := ⊥) (a := a)
    (h.trans (MatrixLinearLatticeNs.submodule_ne_lem 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at IsMvpolyPolySuppLePred16
  exact X.sum_mem_lem_1840 (.inl hN) IsMvpolyPolySuppLePred16

private theorem abs_prop_lem_34 {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (AlgClosureLoc6 p)ˣ) {y : Ω.F}
    (hy : X.Over {N | MatrixLinearNs2552 1 0 N} y) :
    X.Over {N | MatrixLinearNs2552 1 0 N} (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D r) • y) := by
  refine MatrixLinearNs850.Over.tensor_liouville_prop_lem_2 ?_ hy
  rw [ConvexMeasureCellNs8.convex_measure_eq_lem_6262]
  refine MatrixLinearNs850.MatrixLinearNs2312.polynomial_rings_eq_lem_74 ?_ ?_ _
  · rw [X.matrix_linear_eq_lem_11110]
    exact MatrixLinearNs850.Over.zeta (MatrixLinearLatticeNs.submodule_eq_lem_204 ha).1
  · rw [X.matrix_linear_mem_lem_578]
    exact MatrixLinearNs850.Over.zeta (MatrixLinearLatticeNs.submodule_eq_lem_204 ha).2

theorem witt_subspace_le_lem_1058 : IsWittTeichmullerPrimeExistsPred4 := by
  intro lim cancel h_step_hyp_7732 p _ m Ω κ X O a t v j y ha abs_sum_le_lem_246 hj ⟨hy, absDef_164⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have h_step_hyp_58300 : ∀ D, convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j)) =
      X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j)) := fun D =>
    CoreArithmeticNs1686.core_arithmetic_eq_lem_402 (witt_subspace_prop_lem_628 ha (submodule_eq_lem_286 _ _) (MatrixLinearLatticeNs.submodule_disjoint_le_lem_2 _ _)) D _
  have matrix_linear_eq_of_sum_lem_48 : ∀ D, convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) :=
      fun D =>
    CoreArithmeticNs1686.core_arithmetic_eq_lem_402 (witt_subspace_prop_lem_628 ha (Submodule.fg_span_singleton _) le_rfl) D _
  have IsSumEqZeroPred6 : ∀ D, (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) ⊞₂
      X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) =
      convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • O.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ
          (coreArithmeticDef_62 (convexMeasureDef_40 0)) := by
    intro D
    calc _ = convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) •
          ((y ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) := by
          rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, h_step_hyp_58300, matrix_linear_eq_of_sum_lem_48]
      _ = _ := by rw [absDef_164, ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, matrix_linear_eq_of_sum_lem_48]
  have h0 : ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) 0 = 0 := by simp [abs_sum_le_lem_246]
  obtain ⟨c, hc⟩ := O.convexMeasureDef_208 a t _ ha h0
  rw [witt_subspace_eq_lem_1864] at hc
  have artin_galois_le_lem_2912 : ∀ᶠ D in atTop, MatrixLinearExpansionNs ((convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y ⊞₂ X.ζ
      (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) ⊞₂
      X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) (O.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v.update a
          (WittVector.teichmuller p (t : AlgClosureLoc6 p) * v a)) ⊞₂
      X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [IsSumEqZeroPred6]
    refine (hD.box (MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, h_eq_hyp_3386⟩ := eventually_atTop.1 artin_galois_le_lem_2912
  have matrix_linear_le_lem_666 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
      MatrixLinearExpansionNs (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y)
      (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D' (wittSubspaceDef_788 D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (abs_prop_lem_34 ha D _ hy) (abs_prop_lem_34 ha D' _ hy) ?_
    refine ((h_eq_hyp_3386 D hD).trans (h_eq_hyp_3386 D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 matrix_linear_le_lem_666
  refine ⟨y', ⟨h_step_hyp_7732 p m Ω κ X _ _ y' (fun D => abs_prop_lem_34 ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, artin_galois_le_lem_2912⟩
  simpa using (hD.box (MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) le_rfl)).box
      (MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) le_rfl)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace MatrixLinearNs2422

variable {p m : ℕ}

theorem matrix_linear_eq_lem_8444 {g : MatrixLinearNs806 p m} {i : ℕ} {a : IsSubmoduleIffPred42 p m} (h0 : a 0 = 0) (hi : a i = 0)
    (hg : IsCoreArithmeticEqPred504 g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have h_ne_zero_hyp_608 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • convexMeasureDef_40 (p := p) (j := m) l := by simp [convexMeasureDef_40]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne h_ne_zero_hyp_608 hli]

theorem matrix_linear_eq_lem_4340 {g : MatrixLinearNs806 p m} {i : ℕ} {a : IsSubmoduleIffPred42 p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : IsCoreArithmeticEqPred504 g i)
    (j : ℕ) :
    matrix_linear_eq_lem_120 g (mvpolyPolyDef_42 a j) = mvpolyPolyDef_42 a j := by
  rw [matrix_linear_eq_lem_120, mvpolyPolyDef_42, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      matrix_linear_eq_lem_8444 h0 hi hg]

end MatrixLinearNs2422

theorem matrix_linear_eq_lem_4344 : MatrixLinearNs2422 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.matrix_linear_eq_lem_3236 g (Or.inl (submodule_eq_lem_286 a j)), MatrixLinearNs2422.matrix_linear_eq_lem_4340 h0 hi hg]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

variable {p m : ℕ}

private lemma submodule_eq_zero_lem_46 {k l : ℕ} (artin_galois_exists_lem_838 : k ≠ l) : (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m) ∈ hyp (1 : MatrixLinearNs806 p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 artin_galois_exists_lem_838, rfl⟩

private lemma matrix_linear_eq_zero_lem_1158 {l : ℕ} {x : IsSubmoduleIffPred42 p m} (hx : x ∈ hyp (1 : MatrixLinearNs806 p m) l) :
    x l = 0 := by
  have hle : hyp (1 : MatrixLinearNs806 p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have artin_galois_exists_lem_838 : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [PlacedTensorLiouville.MatrixLinearNs370.matrix_linear_exists_lem, convexMeasureDef_40, artin_galois_exists_lem_838]
  simpa using hle hx

private lemma matrix_linear_eq_of_zmod_lem_104 {s : MatrixLinearNs806 p m} {i : ℕ} (hs : IsCoreArithmeticEqPred504 s i) (k : ℕ)
    (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : IsSubmoduleIffPred42 p m) = c • convexMeasureDef_40 k := by simp [convexMeasureDef_40]
  rw [hk, map_smul, hs k]
  simp [convexMeasureDef_40]

private lemma matrix_linear_eq_lem_5312 {s : MatrixLinearNs806 p m} {i : ℕ} (hs : IsCoreArithmeticEqPred504 s i) {x : IsSubmoduleIffPred42 p m}
    (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [matrix_linear_eq_of_zmod_lem_104 hs, Equiv.swap_apply_of_ne_of_ne core_arithmetic_exists_lem_758 hki]

private lemma matrix_linear_eq_lem_7764 {g s : MatrixLinearNs806 p m} {i : ℕ} (hs : IsCoreArithmeticEqPred504 s i) (hg0 : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0)
    (hgi : g.1 (convexMeasureDef_40 i) = convexMeasureDef_40 i) (infPlaceFinPlaceDiscrDef : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) (hhi : matrix_linear_eq_lem_120 g (hyp 1 i) = hyp 1 i)
    (k : ℕ) :
    s.1 (g.1 (convexMeasureDef_40 k)) = g.1 (s.1 (convexMeasureDef_40 k)) := by
  by_cases core_arithmetic_exists_lem_758 : k = 0
  · subst core_arithmetic_exists_lem_758
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have h_step_hyp_62996 : g.1 (convexMeasureDef_40 k) ∈ hyp (1 : MatrixLinearNs806 p m) 0 := by
    rw [← infPlaceFinPlaceDiscrDef]; exact Submodule.mem_map_of_mem (submodule_eq_zero_lem_46 core_arithmetic_exists_lem_758)
  have h_step_hyp_21864 : g.1 (convexMeasureDef_40 k) ∈ hyp (1 : MatrixLinearNs806 p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (submodule_eq_zero_lem_46 hki)
  rw [matrix_linear_eq_lem_5312 hs (matrix_linear_eq_zero_lem_1158 h_step_hyp_62996)
      (matrix_linear_eq_zero_lem_1158 h_step_hyp_21864), hs k,
    Equiv.swap_apply_of_ne_of_ne core_arithmetic_exists_lem_758 hki]

theorem matrix_linear_eq_lem_6846 : IsPrimeEqPred4 := by
  intro p _ m g s i hs hg0 hgi infPlaceFinPlaceDiscrDef hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : IsSubmoduleIffPred42 p m) = c • convexMeasureDef_40 k := by simp [convexMeasureDef_40]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [matrix_linear_eq_lem_7764 hs hg0 hgi infPlaceFinPlaceDiscrDef hhi k]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end
