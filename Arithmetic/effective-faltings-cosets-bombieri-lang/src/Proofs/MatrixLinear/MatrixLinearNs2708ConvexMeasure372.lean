module

public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2708
open PlacedTensorLiouville.MatrixLinearNs370
variable {p m a b : ℕ}

def convexMeasureDef_372 (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem matrix_linear_ne_lem_86 (h : a ≠ b) (l : ℕ) : convexMeasureDef_372 a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [convexMeasureDef_372, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  grind
theorem abs_eq_lem_704 (h : a ≠ b) : suppAbsDef p m (convexMeasureDef_372 a b) 1 = .span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} := by
  have : {l | convexMeasureDef_372 a b l = 1} = {a, b} := Set.ext fun l => by
    simp only [Set.mem_ofPred_eq, matrix_linear_ne_lem_86 h, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  rw [suppAbsDef, this, Finsupp.supported_eq_span_single, Set.image_pair]

theorem submodule_zmod_eq_lem_30 (v : IsSubmoduleIffPred42 p m) : coreArithmeticDef_62 (-v) = coreArithmeticDef_62 v := by
  rw [← neg_one_smul (ZMod (p ^ (m + 1))) v]
  exact Submodule.span_singleton_smul_eq isUnit_neg_one v
theorem submodule_zmod_eq_lem_16 {u : ZMod (p ^ (m + 1))} (hu : IsUnit u) (n : ℕ) (v : IsSubmoduleIffPred42 p m) : coreArithmeticDef_62 (n • u • v) = coreArithmeticDef_62 (n • v) := by
  rw [smul_comm]
  exact Submodule.span_singleton_smul_eq hu _
theorem matrix_linear_eq_zero_of_zmod_lem_16 (i : ℕ) (s : ZMod (p ^ (m + 1))) : (absDef_232 i a b s).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem submodule_zmod_le_lem_2 (v w : IsSubmoduleIffPred42 p m) : (Submodule.span _ {v, w} : CoreArithmeticNs3798 p m).FG := Submodule.fg_span (Set.toFinite _)
theorem matrix_linear_le_of_zmod_lem_14 (i : ℕ) (s : ZMod (p ^ (m + 1))) : absDef_232 i a b s ≤ .span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} := by
  have ha : convexMeasureDef_40 a ∈ (.span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} : CoreArithmeticNs3798 p m) := Submodule.subset_span (by simp)
  have hb : convexMeasureDef_40 b ∈ (.span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} : CoreArithmeticNs3798 p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem hb _))
theorem matrix_linear_eq_of_zmod_lem_14 {g : MatrixLinearNs806 p m} (h₀ : MatrixLinearNs370.matrix_linear_exists_lem g 0 = convexMeasureDef_40 a) (h₁ : MatrixLinearNs370.matrix_linear_exists_lem g 1 = convexMeasureDef_40 b) (s : ZMod (p ^ (m + 1))) :
    submoduleAbsZmodDef g s = absDef_232 0 a b s := by
  rw [submoduleAbsZmodDef, absDef_232, h₀, h₁, Submodule.span_insert, pow_zero, one_smul, zero_add, pow_one, Nat.cast_smul_eq_nsmul]

theorem submodule_prime_ne_lem_2 [Fact p.Prime] : hyp 1 a ⊔ .span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} = (⊤ : CoreArithmeticNs3798 p m) :=
  top_le_iff.1 ((matrix_linear_eq_lem_7954 (1 : MatrixLinearNs806 p m) a).symm.sup_eq_top.ge.trans
    (sup_le_sup_left (Submodule.span_mono (by simp [matrix_linear_ne_zero_lem_858])) _))
theorem matrix_linear_le_of_prime_lem [Fact p.Prime] (h : a ≠ b) : hyp 1 a ⊓ .span _ {convexMeasureDef_40 a, convexMeasureDef_40 b} = (coreArithmeticDef_62 (convexMeasureDef_40 b) : CoreArithmeticNs3798 p m) := by
  have le : (coreArithmeticDef_62 (convexMeasureDef_40 b) : CoreArithmeticNs3798 p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem ..).2 (zmod_iff_lem_72.2 (Finsupp.single_eq_of_ne h))
  rw [Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    ← matrix_linear_ne_zero_lem_858 a, (matrix_linear_eq_lem_7954 (1 : MatrixLinearNs806 p m) a).inf_eq_bot, sup_bot_eq]

theorem matrix_linear_eq_of_zmod_lem_162 (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    matrix_linear_eq_lem_120 (zmodZmodDef_192 b u) (absDef_232 i a b s) = absDef_232 i a b (s * u.1) := by
  rw [absDef_232, absDef_232, matrix_linear_eq_lem_120, Submodule.map_sup, ← matrix_linear_eq_lem_120, ← matrix_linear_eq_lem_120, submodule_eq_lem_302, submodule_eq_lem_302, map_nsmul, map_nsmul, map_add, map_smul, matrix_linear_ne_lem_6,
    matrix_linear_iff_lem_1036 u h, submodule_zmod_eq_lem_16 u.isUnit, smul_smul]

def matrixLinearDef_1148 (p m a b : ℕ) : MatrixLinearNs806 p m := convexMeasureDef_476 a (convexMeasureDef_40 b) * zmodZmodDef_192 b (-1)
theorem matrix_linear_ne_lem_52 (h : a ≠ b) : (matrixLinearDef_1148 p m a b).1 (convexMeasureDef_40 a) = convexMeasureDef_40 a + convexMeasureDef_40 b := by
  rw [matrixLinearDef_1148, MatrixLinearNs806.matrix_linear_eq_lem_154, matrix_linear_iff_lem_1036 _ h, matrix_linear_eq_zero_lem_1020, Finsupp.erase_single_ne h]
theorem matrix_linear_ne_lem_8 (h : a ≠ b) : (matrixLinearDef_1148 p m a b).1 (convexMeasureDef_40 b) = -convexMeasureDef_40 b := by
  rw [matrixLinearDef_1148, MatrixLinearNs806.matrix_linear_eq_lem_154, matrix_linear_ne_lem_6, map_smul, matrix_linear_eq_lem_5404 _ h.symm, Units.val_neg, Units.val_one, neg_one_smul]
theorem submodule_ne_lem_6 (h : a ≠ b) : matrix_linear_eq_lem_120 (matrixLinearDef_1148 p m a b) (absDef_232 0 a b 1) = absDef_232 0 a b 0 := by
  rw [absDef_232, absDef_232, matrix_linear_eq_lem_120, Submodule.map_sup, ← matrix_linear_eq_lem_120, ← matrix_linear_eq_lem_120, submodule_eq_lem_302, submodule_eq_lem_302, map_nsmul, map_nsmul, map_add, map_smul, matrix_linear_ne_lem_52 h,
    matrix_linear_ne_lem_8 h, smul_neg (p ^ (0 + 1)), submodule_zmod_eq_lem_30, one_smul, zero_smul, add_neg_cancel_right, add_zero]
theorem submodule_eq_lem_26 (h : a ≠ b) : MatrixLinearNs614 (matrixLinearDef_1148 p m a b) (convexMeasureDef_372 a b) (convexMeasureDef_372 a b) := by
  refine (submodule_abs_zmod_eq_lem ?_).mul (matrix_linear_eq_lem_4356 _ b _)
  rw [Finsupp.erase_single_ne h, matrix_linear_ne_lem_86 h a, ite_eq_left (by simp), abs_eq_lem_704 h]
  exact Submodule.subset_span (by simp)

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2708
