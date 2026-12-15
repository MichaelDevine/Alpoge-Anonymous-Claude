module

public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2708
open PlacedTensorLiouville.MatrixLinearNs370
variable {p m a b : ℕ}

def convexMeasureDef_372 (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem matrix_linear_ne_lem_86 (h : a ≠ b) (l : ℕ) : convexMeasureDef_372 a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [convexMeasureDef_372, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> omega
theorem abs_eq_lem_704 (h : a ≠ b) : suppAbsDef p m (convexMeasureDef_372 a b) 1 = .span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} := by
  rw [suppAbsDef, Finsupp.supported_eq_span_single, show {l | convexMeasureDef_372 a b l = 1} = {a, b} from
    Set.ext fun l => by simp [matrix_linear_ne_lem_86 h, or_iff_not_imp_left], Set.image_pair]

theorem submodule_zmod_eq_lem_30 (v : IsSubmoduleIffPred42 p m) : coreArithmeticDef_62 (-v) = coreArithmeticDef_62 v := by
  rw [coreArithmeticDef_62, ← Set.neg_singleton, Submodule.span_neg]
theorem matrix_linear_eq_zero_of_zmod_lem_16 (i : ℕ) (s : ZMod (p ^ (m + 1))) : (absDef_232 i a b s).FG := by
  exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem submodule_zmod_le_lem_2 (v w : IsSubmoduleIffPred42 p m) : (Submodule.span _ {v, w} : CoreArithmeticNs3798 p m).FG := by
  exact Submodule.fg_span (Set.toFinite _)
theorem matrix_linear_le_of_zmod_lem_14 (i : ℕ) (s : ZMod (p ^ (m + 1))) : absDef_232 i a b s ≤ .span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} := by
  have ha : convexMeasureDef_40 a ∈ (.span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} : CoreArithmeticNs3798 p m) := Submodule.subset_span (by simp)
  have hb : convexMeasureDef_40 b ∈ (.span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} : CoreArithmeticNs3798 p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (nsmul_mem hb _))
theorem matrix_linear_eq_of_zmod_lem_14 {g : MatrixLinearNs806 p m} (h₀ : MatrixLinearNs370.matrix_linear_exists_lem g 0 = convexMeasureDef_40 a) (h₁ : MatrixLinearNs370.matrix_linear_exists_lem g 1 = convexMeasureDef_40 b)
    (s : ZMod (p ^ (m + 1))) :
    submoduleAbsZmodDef g s = absDef_232 0 a b s := by
  simp [submoduleAbsZmodDef, absDef_232, h₀, h₁, Submodule.span_insert]

theorem submodule_prime_ne_lem_2 [Fact p.Prime] : hyp 1 a ⊔ .span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} = (⊤ : CoreArithmeticNs3798 p m) := by
  refine top_unique ((matrix_linear_eq_lem_7954 (1 : MatrixLinearNs806 p m) a).symm.sup_eq_top.ge.trans (sup_le_sup_left ?_ _))
  exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
theorem matrix_linear_le_of_prime_lem [Fact p.Prime] (h : a ≠ b) :
    hyp 1 a ⊓ .span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} = (coreArithmeticDef_62 (convexMeasureDef_40 b) : CoreArithmeticNs3798 p m) := by
  rw [Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _
      ((Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_72.2 (Finsupp.single_eq_of_ne h))),
    show Submodule.span _ {convexMeasureDef_40 a} ⊓ hyp 1 a = ⊥ from (matrix_linear_eq_lem_7954 (1 : MatrixLinearNs806 p m) a).inf_eq_bot,
    sup_bot_eq]

private theorem submodule_zmod_ne_lem (g : MatrixLinearNs806 p m) (N N' : CoreArithmeticNs3798 p m) : matrix_linear_eq_lem_120 g (N ⊔ N') = matrix_linear_eq_lem_120 g N ⊔ matrix_linear_eq_lem_120 g N' :=
  Submodule.map_sup _ _ _

theorem matrix_linear_eq_of_zmod_lem_162 (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    matrix_linear_eq_lem_120 (zmodZmodDef_192 b u) (absDef_232 i a b s) = absDef_232 i a b (s * u.1) := by
  rw [absDef_232, absDef_232, submodule_zmod_ne_lem, submodule_eq_lem_302, submodule_eq_lem_302, map_nsmul, map_nsmul, map_add, map_smul, matrix_linear_iff_lem_1036 u h,
    matrix_linear_ne_lem_6, smul_smul, smul_comm (p ^ (i + 1)) u.1]
  exact congrArg (_ ⊔ ·) (Submodule.span_singleton_smul_eq u.isUnit _)

def matrixLinearDef_1148 (p m a b : ℕ) : MatrixLinearNs806 p m := convexMeasureDef_476 a (convexMeasureDef_40 b) * zmodZmodDef_192 b (-1)
theorem matrix_linear_ne_lem_52 (h : a ≠ b) : (matrixLinearDef_1148 p m a b).1 (convexMeasureDef_40 a) = convexMeasureDef_40 a + convexMeasureDef_40 b := by
  rw [matrixLinearDef_1148, MatrixLinearNs806.matrix_linear_eq_lem_154, matrix_linear_iff_lem_1036 _ h, matrix_linear_eq_zero_lem_1020, Finsupp.erase_single_ne h]
theorem matrix_linear_ne_lem_8 (h : a ≠ b) : (matrixLinearDef_1148 p m a b).1 (convexMeasureDef_40 b) = -convexMeasureDef_40 b := by
  rw [matrixLinearDef_1148, MatrixLinearNs806.matrix_linear_eq_lem_154, matrix_linear_ne_lem_6, Units.val_neg, Units.val_one, neg_one_smul, map_neg,
    matrix_linear_eq_lem_5404 _ h.symm]
theorem submodule_ne_lem_6 (h : a ≠ b) : matrix_linear_eq_lem_120 (matrixLinearDef_1148 p m a b) (absDef_232 0 a b 1) = absDef_232 0 a b 0 := by
  rw [absDef_232, absDef_232, submodule_zmod_ne_lem, submodule_eq_lem_302, submodule_eq_lem_302, map_nsmul, map_nsmul, map_add, map_smul, matrix_linear_ne_lem_52 h, matrix_linear_ne_lem_8 h,
  one_smul, add_neg_cancel_right, zero_smul, add_zero, smul_neg, submodule_zmod_eq_lem_30]
theorem submodule_eq_lem_26 (h : a ≠ b) : MatrixLinearNs614 (matrixLinearDef_1148 p m a b) (convexMeasureDef_372 a b) (convexMeasureDef_372 a b) := by
  refine (submodule_abs_zmod_eq_lem ?_).mul (matrix_linear_eq_lem_4356 _ b _)
  rw [Finsupp.erase_single_ne h, show convexMeasureDef_372 a b a = 1 by simp [matrix_linear_ne_lem_86 h], abs_eq_lem_704 h]
  exact Submodule.subset_span (by simp)

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2708
