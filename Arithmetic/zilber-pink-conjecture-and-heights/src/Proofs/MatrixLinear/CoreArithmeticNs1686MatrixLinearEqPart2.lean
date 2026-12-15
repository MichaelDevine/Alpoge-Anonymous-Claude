module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14Part2

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs1686
open PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : CoreArithmeticNs3798 p m} {u v : IsSubmoduleIffPred42 p m}
  {s q : ZMod (p ^ (m + 1))}

theorem matrix_linear_eq_lem_154 (g g' : MatrixLinearNs806 p m) (v : IsSubmoduleIffPred42 p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem submodule_eq_lem_302 (g : MatrixLinearNs806 p m) (v : IsSubmoduleIffPred42 p m) : matrix_linear_eq_lem_120 g (coreArithmeticDef_62 v) = coreArithmeticDef_62 (g.1 v) := MatrixLinearNs1650.submodule_eq_lem_302 g v

private theorem matrix_linear_le_lem_1884 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) N = N :=
  submodule_eq_lem_230 fun v => ⟨fun core_arithmetic_eq_lem_15176 => by simpa [matrix_linear_eq_lem_12624] using N.sub_mem core_arithmetic_eq_lem_15176 (h _ core_arithmetic_eq_lem_15176),
    fun core_arithmetic_eq_lem_15176 => N.add_mem core_arithmetic_eq_lem_15176 (h v core_arithmetic_eq_lem_15176)⟩

theorem matrix_linear_eq_lem_7960 (u : IsSubmoduleIffPred42 p m) (h : N ≤ hyp 1 a) : matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) N = N :=
  matrix_linear_le_lem_1884 fun v core_arithmetic_eq_lem_15176 => by simp [zmod_iff_lem_72.1 (h core_arithmetic_eq_lem_15176)]

theorem matrix_linear_iff_lem_172 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) N = N := matrix_linear_le_lem_1884 h

theorem submodule_abs_zmod_eq_lem (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    MatrixLinearNs614 (convexMeasureDef_476 a (q • convexMeasureDef_40 b : IsSubmoduleIffPred42 p m)) k k :=
  MatrixLinearNs1650.submodule_abs_zmod_eq_lem (supp_iff_lem_14.2 fun l hl => by
    rcases eq_or_ne l b with rfl | hb
    · exact absurd h hl
    · simp [Finsupp.erase_apply, Finsupp.single_apply, hb.symm])

theorem matrix_linear_eq_lem_6092 {w : ℤ} (h : N ≤ suppAbsDef p m k w) : WittSubspaceNs908 k N := MatrixLinearNs1650.matrix_linear_eq_lem_6092 h

theorem matrix_linear_le_lem_258 (h : WittSubspaceNs908 k N) (h' : WittSubspaceNs908 k N') : WittSubspaceNs908 k (N ⊔ N') :=
  le_antisymm (sup_le (h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left))
    (h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)))
    (iSup_le fun _ => inf_le_left)

theorem matrix_linear_eq_lem_9184 (h : N ≤ hyp 1 a) : WittSubspaceNs908 (Finsupp.single a 1) N :=
  matrix_linear_eq_lem_6092 (w := 0) fun v core_arithmetic_eq_lem_15176 => supp_iff_lem_14.2 fun l hl => by
    have := zmod_iff_lem_72.1 (h core_arithmetic_eq_lem_15176)
    by_cases e : a = l <;> simp_all [Finsupp.single_apply]

theorem matrix_linear_eq_of_zmod_lem_114 (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) :
    WittSubspaceNs908 k (coreArithmeticDef_62 (q • convexMeasureDef_40 a : IsSubmoduleIffPred42 p m)) :=
  matrix_linear_eq_lem_6092 ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ q (Finsupp.single_mem_supported _ _ (rfl : k a = k a))))

theorem zmod_eq_lem_90 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : absDef_232 i a b s =
    coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) ^ i • (convexMeasureDef_40 a + s • convexMeasureDef_40 b)) ⊔
      coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • convexMeasureDef_40 b) := by
  simp only [absDef_232, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem submodule_zmod_eq_lem_32 (v : IsSubmoduleIffPred42 p m) : (coreArithmeticDef_62 v).FG := Submodule.fg_span_singleton v
theorem matrix_linear_eq_zero_of_zmod_lem_16 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (absDef_232 i a b s).FG := (submodule_zmod_eq_lem_32 _).sup (submodule_zmod_eq_lem_32 _)
theorem submodule_ne_lem (h : v c = 0) : coreArithmeticDef_62 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_72.2 h)
theorem zmod_le_lem_46 (ha : c ≠ a) (hb : c ≠ b) : absDef_232 i a b s ≤ hyp 1 c :=
  sup_le (submodule_ne_lem (by simp [Finsupp.single_apply, ha.symm, hb.symm]))
    (submodule_ne_lem (by simp [Finsupp.single_apply, hb.symm]))

theorem zmod_ne_lem_18 (k : ℕ →₀ ℤ) : WittSubspaceNs908 k (absDef_232 i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [zmod_eq_lem_90, zero_smul, add_zero]
  exact matrix_linear_le_lem_258 (matrix_linear_eq_of_zmod_lem_114 _ _ _) (matrix_linear_eq_of_zmod_lem_114 _ _ _)

theorem matrix_linear_eq_of_zmod_lem_68 (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    matrix_linear_eq_lem_120 (convexMeasureDef_476 a (q • convexMeasureDef_40 b)) (absDef_232 i a b s) = absDef_232 i a b (s + q) := by
  rw [zmod_eq_lem_90, zmod_eq_lem_90, submodule_eq_lem_216, submodule_eq_lem_302, submodule_eq_lem_302]
  congr 2 <;> simp [matrix_linear_eq_lem_12624, Finsupp.erase_single_ne h, Finsupp.single_apply, h, h.symm] <;>
    module

def mvpoly_poly_coeff_ne_zero_lem (q : ZMod (p ^ (m + 1))) (c d : ℕ) : CoreArithmeticNs3798 p m := coreArithmeticDef_62 (q • convexMeasureDef_40 c) ⊔ coreArithmeticDef_62 (q • convexMeasureDef_40 d)

theorem matrix_linear_eq_lem_12768 : (mvpoly_poly_coeff_ne_zero_lem q c d).FG := (submodule_zmod_eq_lem_32 _).sup (submodule_zmod_eq_lem_32 _)
theorem matrix_linear_ne_lem_16 (k : ℕ →₀ ℤ) : WittSubspaceNs908 k (mvpoly_poly_coeff_ne_zero_lem q c d) :=
  matrix_linear_le_lem_258 (matrix_linear_eq_of_zmod_lem_114 _ _ _) (matrix_linear_eq_of_zmod_lem_114 _ _ _)
theorem zmod_iff_lem_26 (hc : a ≠ c) (hd : a ≠ d) : mvpoly_poly_coeff_ne_zero_lem q c d ≤ hyp 1 a :=
  sup_le (submodule_ne_lem (by simp [Finsupp.single_apply, hc.symm]))
    (submodule_ne_lem (by simp [Finsupp.single_apply, hd.symm]))
theorem submodule_zmod_le_lem {w : IsSubmoduleIffPred42 p m} :
    w ∈ coreArithmeticDef_62 u ⊔ coreArithmeticDef_62 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.mem_span_pair, Submodule.span_insert]
theorem submodule_iff_lem_202 : mvpoly_poly_coeff_ne_zero_lem q c d ≤ mvpoly_poly_coeff_ne_zero_lem 1 c d := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem matrix_linear_iff_lem_326 (h : c ≠ d) : v ∈ mvpoly_poly_coeff_ne_zero_lem 1 c d ↔ v c • convexMeasureDef_40 c + v d • convexMeasureDef_40 d = v := by
  rw [mvpoly_poly_coeff_ne_zero_lem, submodule_zmod_le_lem]
  refine ⟨?_, fun e => ⟨_, _, by simpa using e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [Finsupp.single_apply, h, h.symm]

theorem submodule_eq_lem_130 (h : c ≠ d) : IsCompl (mvpoly_poly_coeff_ne_zero_lem 1 c d : CoreArithmeticNs3798 p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v core_arithmetic_eq_lem_15176 hv' => ?_,
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv'
    rw [← (matrix_linear_iff_lem_326 h).1 core_arithmetic_eq_lem_15176, zmod_iff_lem_72.1 h1, zmod_iff_lem_72.1 h2]
    simp
  · refine Submodule.mem_sup.2 ⟨v c • convexMeasureDef_40 c + v d • convexMeasureDef_40 d, (matrix_linear_iff_lem_326 h).2 ?_,
      v - (v c • convexMeasureDef_40 c + v d • convexMeasureDef_40 d), Submodule.mem_inf.2 ⟨zmod_iff_lem_72.2 ?_, zmod_iff_lem_72.2 ?_⟩,
      add_sub_cancel _ _⟩ <;> simp [Finsupp.single_apply, h, h.symm]

theorem zmod_mem_lem_38 (c d i : ℕ) : (mvpoly_poly_coeff_ne_zero_lem ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : CoreArithmeticNs3798 p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]
  rfl

theorem matrix_linear_eq_lem_3116 (h : c ≠ d) : matrix_linear_eq_lem_120 (convexMeasureDef_476 c (convexMeasureDef_40 d)) (mvpoly_poly_coeff_ne_zero_lem q c d) = mvpoly_poly_coeff_ne_zero_lem q c d :=
  matrix_linear_iff_lem_172 fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨x, y, rfl⟩ := submodule_zmod_le_lem.1 core_arithmetic_eq_lem_15176
    refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨x, ?_⟩)
    simp [Finsupp.erase_single_ne h, Finsupp.single_apply, h.symm]

structure WittSubspaceNs66 (a b c d : ℕ) : Prop where
  matrixLinearDef_184 : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  complexAnalyticDef_134 : b ≠ c
  IsMvpolyPolyCardExistsPred10 : b ≠ d
  cd : c ≠ d

theorem WittSubspaceNs66.symm (h : WittSubspaceNs66 a b c d) : WittSubspaceNs66 c d a b :=
  ⟨h.cd, h.ac.symm, h.complexAnalyticDef_134.symm, h.ad.symm, h.IsMvpolyPolyCardExistsPred10.symm, h.matrixLinearDef_184⟩
theorem zmod_exists_lem (h : a ≠ b) : ∃ c d, WittSubspaceNs66 a b c d :=
  ⟨a + b + 1, a + b + 2, by constructor <;> omega⟩

private theorem WittSubspaceNs66.matrix_linear_ne_zero_of_matrix_lem_2 (h : WittSubspaceNs66 a b c d) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  omega

def zmodDef_138 (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : MatrixLinearNs806 p m := convexMeasureDef_476 c (q • convexMeasureDef_40 a) * convexMeasureDef_476 d (q • convexMeasureDef_40 b)

theorem matrix_linear_eq_lem_13374 (h : WittSubspaceNs66 a b c d) (v : IsSubmoduleIffPred42 p m) :
    (zmodDef_138 q a b c d).1 v = v + (v c * q) • convexMeasureDef_40 a + (v d * q) • convexMeasureDef_40 b := by
  simp [zmodDef_138, matrix_linear_eq_lem_154, matrix_linear_eq_lem_12624, Finsupp.erase_single_ne, Finsupp.single_apply, h.matrix_linear_ne_zero_of_matrix_lem_2]
  module

theorem matrix_linear_eq_lem_3150 (h : WittSubspaceNs66 a b c d) :
    convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d) * zmodDef_138 q a b c d =
      zmodDef_138 q a b c d * (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [matrix_linear_eq_lem_154, matrix_linear_eq_lem_13374 h, matrix_linear_eq_lem_12624, Finsupp.erase_single_ne, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne, smul_eq_mul, mul_one,
    mul_zero, add_zero, h.matrix_linear_ne_zero_of_matrix_lem_2, ne_eq, not_false_eq_true]
  module

theorem zmod_eq_lem_1166 (h : WittSubspaceNs66 a b c d) :
    matrix_linear_eq_lem_120 (zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (absDef_232 0 c d s) =
    coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) ^ i • (convexMeasureDef_40 a + s • convexMeasureDef_40 b) + (convexMeasureDef_40 c + s • convexMeasureDef_40 d)) ⊔
      coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • convexMeasureDef_40 b + (p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 d) := by
  rw [zmod_eq_lem_90, submodule_eq_lem_216, submodule_eq_lem_302, submodule_eq_lem_302, matrix_linear_eq_lem_13374 h, matrix_linear_eq_lem_13374 h]
  congr 2 <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.matrix_linear_ne_zero_of_matrix_lem_2, ne_eq,
    not_false_eq_true] <;> module

theorem zmod_eq_lem_908 (h : WittSubspaceNs66 a b c d) :
    ((matrix_linear_eq_lem_120 (zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (absDef_232 0 c d s)).map (matrix_linear_iff_of_submodule_lem_24 c)).map (matrix_linear_iff_of_submodule_lem_24 d) =
      absDef_232 i a b s := by
  rw [zmod_eq_lem_1166 h, zmod_eq_lem_90]
  simp only [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [matrix_linear_iff_of_submodule_lem_24, Finsupp.single_apply, h.matrix_linear_ne_zero_of_matrix_lem_2] <;> module

theorem submodule_zmod_lt_lem (h : v ∈ N) : coreArithmeticDef_62 (u + v) ⊔ N = coreArithmeticDef_62 u ⊔ N :=
  le_antisymm
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self u) h)) le_sup_right)
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self (u + v)) h))
      le_sup_right)

theorem zmod_eq_lem_1156 (h : WittSubspaceNs66 a b c d) :
    matrix_linear_eq_lem_120 (zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (absDef_232 0 c d s) ⊔ mvpoly_poly_coeff_ne_zero_lem 1 c d =
      absDef_232 i a b s ⊔ mvpoly_poly_coeff_ne_zero_lem 1 c d := by
  have h1 : convexMeasureDef_40 c + s • convexMeasureDef_40 d ∈ mvpoly_poly_coeff_ne_zero_lem 1 c d := submodule_zmod_le_lem.2 ⟨1, s, by simp⟩
  have h2 : (p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 d ∈ mvpoly_poly_coeff_ne_zero_lem 1 c d :=
    submodule_zmod_le_lem.2 ⟨0, p, by rw [zero_smul, zero_add]; exact congrArg _ (one_smul _ _)⟩
  rw [zmod_eq_lem_1166 h, zmod_eq_lem_90, sup_assoc, submodule_zmod_lt_lem h2, sup_left_comm, submodule_zmod_lt_lem h1, sup_left_comm,
    ← sup_assoc]

theorem zmod_dvd_lem_12 (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have : p ^ (m + 1 - i) * p ^ i ∣ q.val * p ^ i := by
    rw [pow_sub_mul_pow p hi]
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast [ZMod.natCast_zmod_val]; exact h)
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_right (pow_pos (Fact.out : p.Prime).pos i) this
  exact ⟨t, by rw [← ZMod.natCast_zmod_val q, ht]; push_cast; rfl⟩

theorem zmod_eq_lem_546 (h : WittSubspaceNs66 a b c d) (hi : i ≤ m) :
    matrix_linear_eq_lem_120 (zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (absDef_232 0 c d s) ⊓ mvpoly_poly_coeff_ne_zero_lem 1 c d =
      mvpoly_poly_coeff_ne_zero_lem ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have hP : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (m + 1))
  have hQP : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * (p : ZMod (p ^ (m + 1))) ^ i = 0 := by
    rw [pow_sub_mul_pow _ (by omega), hP]
  have hQ : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = (p : ZMod (p ^ (m + 1))) ^ (m - i) * p := by
    rw [← pow_succ]; congr 1; omega
  have h2 : (p : ZMod (p ^ (m + 1))) ^ (m - i) * (p : ZMod (p ^ (m + 1))) ^ (i + 1) = 0 := by
    rw [← pow_add, show m - i + (i + 1) = m + 1 by omega, hP]
  rw [zmod_eq_lem_1166 h]
  refine le_antisymm ?_ (le_inf (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
    (submodule_zmod_le_lem.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), by
      linear_combination (norm := module) hQP • (convexMeasureDef_40 a + s • convexMeasureDef_40 b) - h2 • (s • convexMeasureDef_40 b) +
        hQ • (s • convexMeasureDef_40 d)⟩))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (submodule_zmod_le_lem.2 ⟨0, p ^ (m - i), by
      linear_combination (norm := module) h2 • convexMeasureDef_40 b - hQ • convexMeasureDef_40 d⟩))) submodule_iff_lem_202)
  rintro w ⟨hw, hw'⟩
  obtain ⟨x, y, rfl⟩ := submodule_zmod_le_lem.1 hw
  have ha := congrArg (· a) ((matrix_linear_iff_lem_326 h.cd).1 hw')
  have hb := congrArg (· b) ((matrix_linear_iff_lem_326 h.cd).1 hw')
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.matrix_linear_ne_zero_of_matrix_lem_2, ne_eq,
    not_false_eq_true] at ha hb
  obtain ⟨x', rfl⟩ := zmod_dvd_lem_12 (by omega) ha.symm
  obtain ⟨z, hz⟩ := zmod_dvd_lem_12 (i := i)
    (q := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x' * s + y * (p : ZMod (p ^ (m + 1))))
    (by omega) (by linear_combination -hb)
  exact submodule_zmod_le_lem.2 ⟨x', z, by linear_combination (norm := module) -(hz • convexMeasureDef_40 d) -
    hz • ((p : ZMod (p ^ (m + 1))) ^ i • convexMeasureDef_40 b) - hQP • (z • convexMeasureDef_40 b + x' • convexMeasureDef_40 a)⟩

theorem matrix_linear_eq_lem_9570 (h : WittSubspaceNs66 a b c d) : (absDef_232 i a b s ⊔ mvpoly_poly_coeff_ne_zero_lem q c d) ⊓ mvpoly_poly_coeff_ne_zero_lem 1 c d = mvpoly_poly_coeff_ne_zero_lem q c d := by
  rw [sup_comm, sup_inf_assoc_of_le _ submodule_iff_lem_202, disjoint_iff.1
    ((submodule_eq_lem_130 h.cd).disjoint.symm.mono_left
      (le_inf (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm) (zmod_le_lem_46 h.ad.symm h.IsMvpolyPolyCardExistsPred10.symm))), sup_bot_eq]

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs1686
