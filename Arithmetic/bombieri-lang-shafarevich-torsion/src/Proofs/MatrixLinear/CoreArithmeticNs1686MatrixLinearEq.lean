module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62
public import Proofs.MatrixLinear.MatrixLinearNs1650Low

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs1686
open PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : CoreArithmeticNs3798 p m} {u v : IsSubmoduleIffPred42 p m}
  {s q : ZMod (p ^ (m + 1))}

theorem matrix_linear_eq_lem_154 (g g' : MatrixLinearNs806 p m) (v : IsSubmoduleIffPred42 p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem submodule_eq_lem_302 (g : MatrixLinearNs806 p m) (v : IsSubmoduleIffPred42 p m) : matrix_linear_eq_lem_120 g (coreArithmeticDef_62 v) = coreArithmeticDef_62 (g.1 v) := by
  rw [coreArithmeticDef_62, submodule_eq_lem_10, Set.image_singleton]

theorem matrix_linear_le_lem_786 (u : IsSubmoduleIffPred42 p m) (h : v a = 0) : (convexMeasureDef_476 a u).1 v = v := by rw [matrix_linear_eq_lem_12624, h, zero_smul, add_zero]

theorem matrix_linear_eq_lem_7960 (u : IsSubmoduleIffPred42 p m) (h : N ≤ hyp 1 a) : matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) N = N := by
  ext v
  refine ⟨?_, fun core_arithmetic_eq_lem_15176 => ⟨v, core_arithmetic_eq_lem_15176, matrix_linear_le_lem_786 u (zmod_iff_lem_72.1 (h core_arithmetic_eq_lem_15176))⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact (matrix_linear_le_lem_786 u (zmod_iff_lem_72.1 (h hw))).symm ▸ hw

theorem matrix_linear_mem_lem_280 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : convexMeasureDef_476 a (-u) = (convexMeasureDef_476 a u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← matrix_linear_eq_lem_618, neg_add_cancel, matrix_linear_eq_lem_3310])

theorem matrix_linear_iff_lem_172 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) N = N := by
  refine le_antisymm ?_ fun v core_arithmetic_eq_lem_15176 => ⟨(convexMeasureDef_476 a (-u)).1 v, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact N.add_mem hw (h w hw)
  · rw [matrix_linear_eq_lem_12624, Finsupp.erase_neg, smul_neg]
    exact N.add_mem core_arithmetic_eq_lem_15176 (N.neg_mem (h v core_arithmetic_eq_lem_15176))
  · change (convexMeasureDef_476 a u * convexMeasureDef_476 a (-u)).1 v = v
    rw [matrix_linear_mem_lem_280, mul_inv_cancel]; rfl

theorem supp_iff_lem_14 {w : ℤ} : v ∈ suppAbsDef p m k w ↔ ∀ l, k l ≠ w → v l = 0 := Finsupp.mem_supported' _ _

theorem submodule_abs_zmod_eq_lem (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    MatrixLinearNs614 (convexMeasureDef_476 a (q • convexMeasureDef_40 b : IsSubmoduleIffPred42 p m)) k k := fun w => by
  refine matrix_linear_iff_lem_172 fun v core_arithmetic_eq_lem_15176 => supp_iff_lem_14.2 fun l hl => ?_
  by_cases ha : k a = w
  · have : l ≠ b := fun e => hl (by rw [e, h, ha])
    simp [Finsupp.erase_apply, this]
  · simp [supp_iff_lem_14.1 core_arithmetic_eq_lem_15176 a ha]

theorem matrix_linear_eq_lem_6092 {w : ℤ} (h : N ≤ suppAbsDef p m k w) : WittSubspaceNs908 k N :=
  le_antisymm (le_iSup_of_le w (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem matrix_linear_le_lem_258 (h : WittSubspaceNs908 k N) (h' : WittSubspaceNs908 k N') : WittSubspaceNs908 k (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · exact h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left)
  · exact h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)

theorem matrix_linear_eq_lem_9184 (h : N ≤ hyp 1 a) : WittSubspaceNs908 (Finsupp.single a 1) N := by
  refine matrix_linear_eq_lem_6092 (w := 0) fun v core_arithmetic_eq_lem_15176 => supp_iff_lem_14.2 fun l hl => ?_
  obtain rfl : a = l := by_contra fun e => hl (Finsupp.single_eq_of_ne (Ne.symm e))
  exact zmod_iff_lem_72.1 (h core_arithmetic_eq_lem_15176)

theorem matrix_linear_eq_of_zmod_lem_114 (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) : WittSubspaceNs908 k (coreArithmeticDef_62 (q • convexMeasureDef_40 a : IsSubmoduleIffPred42 p m)) := by
  refine matrix_linear_eq_lem_6092 (w := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (supp_iff_lem_14.2 fun l hl => ?_))
  have : l ≠ a := fun e => hl (by rw [e])
  simp [this]

theorem zmod_eq_lem_90 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : absDef_232 i a b s =
    coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) ^ i • (convexMeasureDef_40 a + s • convexMeasureDef_40 b)) ⊔ coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • convexMeasureDef_40 b) := by
  simp only [absDef_232, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem submodule_zmod_eq_lem_32 (v : IsSubmoduleIffPred42 p m) : (coreArithmeticDef_62 v).FG := Submodule.fg_span_singleton v
theorem matrix_linear_eq_zero_of_zmod_lem_16 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (absDef_232 i a b s).FG := (submodule_zmod_eq_lem_32 _).sup (submodule_zmod_eq_lem_32 _)
theorem submodule_ne_lem (h : v c = 0) : coreArithmeticDef_62 v ≤ hyp 1 c := (Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_72.2 h)
theorem zmod_le_lem_46 (ha : c ≠ a) (hb : c ≠ b) : absDef_232 i a b s ≤ hyp 1 c :=
  sup_le (submodule_ne_lem (by simp [ha, hb])) (submodule_ne_lem (by simp [hb]))

theorem zmod_ne_lem_18 (k : ℕ →₀ ℤ) : WittSubspaceNs908 k (absDef_232 i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [zmod_eq_lem_90, zero_smul, add_zero]
  exact matrix_linear_le_lem_258 (matrix_linear_eq_of_zmod_lem_114 _ _ _) (matrix_linear_eq_of_zmod_lem_114 _ _ _)

theorem matrix_linear_eq_of_zmod_lem_68 (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    matrix_linear_eq_lem_120 (convexMeasureDef_476 a (q • convexMeasureDef_40 b)) (absDef_232 i a b s) = absDef_232 i a b (s + q) := by
  have e : (convexMeasureDef_40 a + s • convexMeasureDef_40 b : IsSubmoduleIffPred42 p m) a = 1 := by simp [h]
  rw [zmod_eq_lem_90, zmod_eq_lem_90, submodule_eq_lem_216, submodule_eq_lem_302, submodule_eq_lem_302, map_smul, map_smul, matrix_linear_le_lem_786 (v := convexMeasureDef_40 b) _ (by simp [h]), matrix_linear_eq_lem_12624, e,
    one_smul, Finsupp.erase_of_notMem_support (by simp [h]), add_smul, add_assoc]

def mvpoly_poly_coeff_ne_zero_lem (q : ZMod (p ^ (m + 1))) (c d : ℕ) : CoreArithmeticNs3798 p m := coreArithmeticDef_62 (q • convexMeasureDef_40 c) ⊔ coreArithmeticDef_62 (q • convexMeasureDef_40 d)

theorem matrix_linear_eq_lem_12768 : (mvpoly_poly_coeff_ne_zero_lem q c d).FG := (submodule_zmod_eq_lem_32 _).sup (submodule_zmod_eq_lem_32 _)
theorem matrix_linear_ne_lem_16 (k : ℕ →₀ ℤ) : WittSubspaceNs908 k (mvpoly_poly_coeff_ne_zero_lem q c d) := matrix_linear_le_lem_258 (matrix_linear_eq_of_zmod_lem_114 _ _ _) (matrix_linear_eq_of_zmod_lem_114 _ _ _)
theorem zmod_iff_lem_26 (hc : a ≠ c) (hd : a ≠ d) : mvpoly_poly_coeff_ne_zero_lem q c d ≤ hyp 1 a :=
  sup_le (submodule_ne_lem (by simp [hc])) (submodule_ne_lem (by simp [hd]))
theorem submodule_zmod_le_lem {w : IsSubmoduleIffPred42 p m} : w ∈ coreArithmeticDef_62 u ⊔ coreArithmeticDef_62 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.span_insert, Submodule.mem_span_pair]
theorem submodule_iff_lem_202 : mvpoly_poly_coeff_ne_zero_lem q c d ≤ mvpoly_poly_coeff_ne_zero_lem 1 c d := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem matrix_linear_iff_lem_326 (h : c ≠ d) : v ∈ mvpoly_poly_coeff_ne_zero_lem 1 c d ↔ v c • convexMeasureDef_40 c + v d • convexMeasureDef_40 d = v := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, one_smul, submodule_zmod_le_lem]
  refine ⟨?_, fun e => ⟨_, _, e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [h, h.symm]

theorem submodule_eq_lem_130 (h : c ≠ d) : IsCompl (mvpoly_poly_coeff_ne_zero_lem 1 c d : CoreArithmeticNs3798 p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v core_arithmetic_eq_lem_15176 hv' => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← (matrix_linear_iff_lem_326 h).1 core_arithmetic_eq_lem_15176, zmod_iff_lem_72.1 hv'.1, zmod_iff_lem_72.1 hv'.2, zero_smul, zero_smul, add_zero]
  · refine Submodule.mem_sup.2 ⟨v c • convexMeasureDef_40 c + v d • convexMeasureDef_40 d, ?_, v - (v c • convexMeasureDef_40 c + v d • convexMeasureDef_40 d), ⟨?_, ?_⟩, by abel⟩
    · exact (matrix_linear_iff_lem_326 h).2 (by simp [h, h.symm])
    · exact zmod_iff_lem_72.2 (by simp [h])
    · exact zmod_iff_lem_72.2 (by simp [h.symm])

theorem zmod_mem_lem_38 (c d i : ℕ) : (mvpoly_poly_coeff_ne_zero_lem ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : CoreArithmeticNs3798 p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]; rfl

theorem matrix_linear_eq_lem_3116 (h : c ≠ d) : matrix_linear_eq_lem_120 (convexMeasureDef_476 c (convexMeasureDef_40 d)) (mvpoly_poly_coeff_ne_zero_lem q c d) = mvpoly_poly_coeff_ne_zero_lem q c d := by
  refine matrix_linear_iff_lem_172 fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨x, y, rfl⟩ := submodule_zmod_le_lem.1 core_arithmetic_eq_lem_15176
  exact submodule_zmod_le_lem.2 ⟨0, x, by simp [h]⟩

structure WittSubspaceNs66 (a b c d : ℕ) : Prop where
  matrixLinearDef_184 : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  complexAnalyticDef_134 : b ≠ c
  IsMvpolyPolyCardExistsPred10 : b ≠ d
  cd : c ≠ d

theorem WittSubspaceNs66.symm (h : WittSubspaceNs66 a b c d) : WittSubspaceNs66 c d a b := ⟨h.cd, h.ac.symm, h.complexAnalyticDef_134.symm, h.ad.symm, h.IsMvpolyPolyCardExistsPred10.symm, h.matrixLinearDef_184⟩
theorem zmod_exists_lem (h : a ≠ b) : ∃ c d, WittSubspaceNs66 a b c d :=
  ⟨a + b + 1, a + b + 2, h, by omega, by omega, by omega, by omega, by omega⟩

def zmodDef_138 (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : MatrixLinearNs806 p m := convexMeasureDef_476 c (q • convexMeasureDef_40 a) * convexMeasureDef_476 d (q • convexMeasureDef_40 b)

theorem matrix_linear_eq_lem_13374 (h : WittSubspaceNs66 a b c d) (v : IsSubmoduleIffPred42 p m) :
    (zmodDef_138 q a b c d).1 v = v + (v c * q) • convexMeasureDef_40 a + (v d * q) • convexMeasureDef_40 b := by
  obtain ⟨matrixLinearDef_184, ac, ad, complexAnalyticDef_134, IsMvpolyPolyCardExistsPred10, cd⟩ := h
  rw [zmodDef_138, matrix_linear_eq_lem_154, matrix_linear_eq_lem_12624, matrix_linear_eq_lem_12624, Finsupp.erase_of_notMem_support (by simp [IsMvpolyPolyCardExistsPred10.symm]),
    Finsupp.erase_of_notMem_support (by simp [ac.symm])]
  have e : (v + v d • q • convexMeasureDef_40 b : IsSubmoduleIffPred42 p m) c = v c := by simp [complexAnalyticDef_134.symm]
  rw [e, mul_smul, mul_smul, add_right_comm]

theorem matrix_linear_eq_lem_3150 (h : WittSubspaceNs66 a b c d) :
    convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d) * zmodDef_138 q a b c d = zmodDef_138 q a b c d * (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [matrix_linear_eq_lem_154, matrix_linear_eq_lem_13374 h, matrix_linear_eq_lem_12624]
  obtain ⟨matrixLinearDef_184, ac, ad, complexAnalyticDef_134, IsMvpolyPolyCardExistsPred10, cd⟩ := h
  rw [Finsupp.erase_of_notMem_support (f := convexMeasureDef_40 b) (by simp [matrixLinearDef_184]),
    Finsupp.erase_of_notMem_support (f := convexMeasureDef_40 d) (by simp [cd])]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ac, complexAnalyticDef_134, IsMvpolyPolyCardExistsPred10, matrixLinearDef_184.symm,
    ad.symm, cd.symm, ite_true, ite_false, smul_eq_mul]
  module

theorem zmod_eq_lem_1166 (h : WittSubspaceNs66 a b c d) : matrix_linear_eq_lem_120 (zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (absDef_232 0 c d s) =
    coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) ^ i • (convexMeasureDef_40 a + s • convexMeasureDef_40 b) + (convexMeasureDef_40 c + s • convexMeasureDef_40 d)) ⊔
      coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • convexMeasureDef_40 b + (p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 d) := by
  rw [zmod_eq_lem_90, submodule_eq_lem_216, submodule_eq_lem_302, submodule_eq_lem_302, matrix_linear_eq_lem_13374 h, matrix_linear_eq_lem_13374 h]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h.cd, h.cd.symm, ite_true, ite_false,
    smul_eq_mul]
  congr 2 <;> module

theorem zmod_eq_lem_908 (h : WittSubspaceNs66 a b c d) :
    ((matrix_linear_eq_lem_120 (zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (absDef_232 0 c d s)).map (matrix_linear_iff_of_submodule_lem_24 c)).map (matrix_linear_iff_of_submodule_lem_24 d) = absDef_232 i a b s := by
  rw [zmod_eq_lem_1166 h, zmod_eq_lem_90]
  simp only [Submodule.map_sup, coreArithmeticDef_62, Submodule.map_span, Set.image_singleton]
  obtain ⟨matrixLinearDef_184, ac, ad, complexAnalyticDef_134, IsMvpolyPolyCardExistsPred10, cd⟩ := h
  congr 3 <;> simp [matrix_linear_iff_of_submodule_lem_24, ac.symm, ad.symm, complexAnalyticDef_134.symm, IsMvpolyPolyCardExistsPred10.symm, cd, cd.symm]
  abel

theorem submodule_zmod_lt_lem (h : v ∈ N) : coreArithmeticDef_62 (u + v) ⊔ N = coreArithmeticDef_62 u ⊔ N := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) h
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (u + v)) (N.neg_mem h)

theorem zmod_eq_lem_1156 (h : WittSubspaceNs66 a b c d) :
    matrix_linear_eq_lem_120 (zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (absDef_232 0 c d s) ⊔ mvpoly_poly_coeff_ne_zero_lem 1 c d = absDef_232 i a b s ⊔ mvpoly_poly_coeff_ne_zero_lem 1 c d := by
  rw [zmod_eq_lem_1166 h, zmod_eq_lem_90, sup_sup_distrib_right, sup_sup_distrib_right (c := mvpoly_poly_coeff_ne_zero_lem 1 c d), submodule_zmod_lt_lem, submodule_zmod_lt_lem]
  · exact submodule_zmod_le_lem.2 ⟨0, p, by simp⟩
  · exact submodule_zmod_le_lem.2 ⟨1, s, by simp⟩

theorem zmod_dvd_lem_12 (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective q
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← Nat.sub_add_cancel hi, pow_add,
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos i)] at h
  exact_mod_cast Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) h

theorem zmod_eq_zero_lem_60 (hi : i ≤ m + 1) : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * p ^ i = 0 := by
  rw [← pow_add, Nat.sub_add_cancel hi, ← Nat.cast_pow, ZMod.natCast_self]

theorem zmod_eq_lem_546 (h : WittSubspaceNs66 a b c d) (hi : i ≤ m) :
    matrix_linear_eq_lem_120 (zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (absDef_232 0 c d s) ⊓ mvpoly_poly_coeff_ne_zero_lem 1 c d =
      mvpoly_poly_coeff_ne_zero_lem ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have z := zmod_eq_zero_lem_60 (p := p) (hi.trans m.le_succ)
  have e : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = p ^ (m - i) * p := by rw [← pow_succ, Nat.sub_add_comm hi]
  rw [zmod_eq_lem_1166 h]
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) submodule_iff_lem_202)
  · rintro v ⟨core_arithmetic_eq_lem_15176, hC⟩
    obtain ⟨x, y, rfl⟩ := submodule_zmod_le_lem.1 core_arithmetic_eq_lem_15176
    have ha := zmod_iff_lem_72.1 (zmod_iff_lem_26 h.ac h.ad hC)
    have hb := zmod_iff_lem_72.1 (zmod_iff_lem_26 h.complexAnalyticDef_134 h.IsMvpolyPolyCardExistsPred10 hC)
    obtain ⟨matrixLinearDef_184, ac, ad, complexAnalyticDef_134, IsMvpolyPolyCardExistsPred10, cd⟩ := h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, matrixLinearDef_184, matrixLinearDef_184.symm, ac.symm,
      ad.symm, complexAnalyticDef_134.symm, IsMvpolyPolyCardExistsPred10.symm, ite_true, ite_false, smul_eq_mul] at ha hb
    have ha' : x * p ^ i = 0 := by linear_combination ha
    have hb' : (x * s + y * p) * p ^ i = 0 := by linear_combination hb
    obtain ⟨x', hx⟩ := zmod_dvd_lem_12 (hi.trans m.le_succ) ha'
    obtain ⟨y', hy⟩ := zmod_dvd_lem_12 (hi.trans m.le_succ) hb'
    refine submodule_zmod_le_lem.2 ⟨x', y', ?_⟩
    linear_combination (norm := module) -hx • convexMeasureDef_40 c - hy • convexMeasureDef_40 d - ha' • convexMeasureDef_40 a - hb' • convexMeasureDef_40 b
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (submodule_zmod_le_lem.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • convexMeasureDef_40 a
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (submodule_zmod_le_lem.2 ⟨0, p ^ (m - i), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • convexMeasureDef_40 b

theorem matrix_linear_eq_lem_9570 (h : WittSubspaceNs66 a b c d) : (absDef_232 i a b s ⊔ mvpoly_poly_coeff_ne_zero_lem q c d) ⊓ mvpoly_poly_coeff_ne_zero_lem 1 c d = mvpoly_poly_coeff_ne_zero_lem q c d := by
  have e : absDef_232 i a b s ⊓ mvpoly_poly_coeff_ne_zero_lem 1 c d = ⊥ := ((submodule_eq_lem_130 h.cd).disjoint.symm.mono_left
    (le_inf (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm) (zmod_le_lem_46 h.ad.symm h.IsMvpolyPolyCardExistsPred10.symm))).eq_bot
  rw [sup_comm, sup_inf_assoc_of_le _ submodule_iff_lem_202, e, sup_bot_eq]

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs1686
