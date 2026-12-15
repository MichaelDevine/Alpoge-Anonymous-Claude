module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650PolyPrimeZmodPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650OverPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIffPred8Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs2418

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

theorem abs_le_lem_2128 {w : ℕ → ℤ} {B : CoreArithmeticNs3798 p m} (h : X.ConvexMeasureNs1716 w B) : X.ConvexMeasureNs1716 (-w) B := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' : B ≤ IsSuppIffPred8 p m {l | (-k) l = w l} := by
    refine le_trans hk (supp_zmod_le_lem_2 ?_)
    intro l hl
    simp only [Set.mem_setOf_eq, Pi.neg_apply, Finsupp.coe_neg] at hl ⊢
    omega
  have h2 := h.2 (-k) hk'
  unfold MatrixLinearNs850.MatrixLinearNs1816 at h2 ⊢
  have h3 := MatrixLinearNs850.matrix_linear_eq_lem_7660 h2
  rwa [neg_neg] at h3

def sumDef_632 (s : Finset ℕ) : IsSubmoduleIffPred42 p m := ∑ l ∈ s, (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)

theorem matrix_linear_mem_lem_1576 {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : (sumDef_632 s : IsSubmoduleIffPred42 p m) a = 1 := by
  unfold sumDef_632
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply, ha]

theorem submodule_mem_lem_194 (s : Finset ℕ) : (sumDef_632 s : IsSubmoduleIffPred42 p m) ∈ IsSuppIffPred8 p m (s : Set ℕ) := by
  unfold sumDef_632
  exact Submodule.sum_mem _ fun l hl => supp_le_lem_14 (Finset.mem_coe.2 hl)

theorem matrix_linear_eq_lem_2228 (s : Finset ℕ) (k : ℕ →₀ ℤ) : X.ConvexMeasureNs1716 k (coreArithmeticDef_62 (sumDef_632 s : IsSubmoduleIffPred42 p m)) := by
  have hB : (coreArithmeticDef_62 (sumDef_632 s : IsSubmoduleIffPred42 p m)).FG := Submodule.fg_span_singleton _
  have hle : coreArithmeticDef_62 (sumDef_632 s : IsSubmoduleIffPred42 p m) ≤ IsSuppIffPred8 p m (s : Set ℕ) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (submodule_mem_lem_194 s)
  induction k using Finsupp.induction_linear with
  | zero =>
    exact MatrixLinearNs850.ConvexMeasureNs1716.IsMvpolyPolySuppLePred16 hB (c := 0) (le_trans hle (supp_zmod_le_lem_2 fun l _ => by simp))
  | add f g hf hg =>
    have h := MatrixLinearNs850.ConvexMeasureNs1716.add hf hg
    rwa [← Finsupp.coe_add] at h
  | single a c =>
    by_cases ha : a ∈ s
    · have h1 : X.ConvexMeasureNs1716 (Finsupp.single a (1 : ℤ)) (coreArithmeticDef_62 (sumDef_632 s : IsSubmoduleIffPred42 p m)) :=
        MatrixLinearNs850.ConvexMeasureNs1716.matrix_linear_eq_lem_11466 hB (X.matrix_linear_ne_zero_lem_622 (matrix_linear_mem_lem_1576 ha))
      induction c using Int.induction_on with
      | zero => simpa using MatrixLinearNs850.ConvexMeasureNs1716.IsMvpolyPolySuppLePred16 hB (w := (0 : ℕ → ℤ)) (c := 0) (le_trans hle (supp_zmod_le_lem_2 fun l _ => by simp))
      | succ n ih =>
        have h := MatrixLinearNs850.ConvexMeasureNs1716.add ih h1
        rwa [← Finsupp.coe_add, ← Finsupp.single_add] at h
      | pred n ih =>
        have h := MatrixLinearNs850.ConvexMeasureNs1716.add ih (abs_le_lem_2128 X h1)
        rwa [← Finsupp.coe_neg, ← Finsupp.coe_add, ← Finsupp.single_neg, ← Finsupp.single_add,
          ← sub_eq_add_neg] at h
    · refine MatrixLinearNs850.ConvexMeasureNs1716.IsMvpolyPolySuppLePred16 hB (c := 0) (le_trans hle (supp_zmod_le_lem_2 fun l hl => ?_))
      have hla : l ≠ a := fun e => ha (e ▸ Finset.mem_coe.1 hl)
      simp [Finsupp.single_apply, Ne.symm hla]

def MatrixLinearNs508 (v : IsSubmoduleIffPred42 p m) : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m :=
  Finsupp.linearCombination (ZMod (p ^ (m + 1))) fun l => Finsupp.single l (v l)

theorem supp_eq_lem_6 (v : IsSubmoduleIffPred42 p m) : MatrixLinearNs508 v (sumDef_632 v.support) = v := by
  unfold MatrixLinearNs508 sumDef_632
  rw [map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.sum_single v

theorem supp_abs_mem_lem (v : IsSubmoduleIffPred42 p m) (w : ℕ → ℤ) : MatrixLinearNs1280 (MatrixLinearNs508 v) w w := by
  intro l
  unfold MatrixLinearNs508
  rw [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.single_mem_supported _ _ (show l ∈ {l' | w l' = w l} from rfl)

theorem matrix_linear_eq_lem_1618 (v : IsSubmoduleIffPred42 p m) (k : ℕ →₀ ℤ) : X.MatrixLinearNs1816 k (coreArithmeticDef_62 v) := by
  have h := MatrixLinearNs850.ConvexMeasureNs1716.map (matrix_linear_eq_lem_2228 X v.support k) (supp_abs_mem_lem v k)
  rw [Submodule.map_span, Set.image_singleton, supp_eq_lem_6] at h
  exact MatrixLinearNs850.ConvexMeasureNs1716.abs_le_lem_1374 h

theorem convex_measure_eq_lem_4570 (k : ℕ →₀ ℤ) (w : IsSubmoduleIffPred42 p m) (j : ℕ) : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : Unit) => X.ζ (mvpolyPolyDef_42 w j) := by
  have h := matrix_linear_eq_lem_1618 X ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • w) k
  unfold MatrixLinearNs850.MatrixLinearNs1816 at h
  unfold mvpolyPolyDef_42
  exact h

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs2418
