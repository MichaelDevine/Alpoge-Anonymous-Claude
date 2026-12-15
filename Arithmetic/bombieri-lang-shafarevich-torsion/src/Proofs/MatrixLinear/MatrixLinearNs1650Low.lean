module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
import Proofs.MatrixLinear.MatrixLinearNs1184WittSubspaceEq

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open MatrixLinearNs370
variable {p m : ℕ}

def low (p m d : ℕ) : CoreArithmeticNs3798 p m := Finsupp.supported _ _ (Set.Iio d)

def IsPrimeIffPred22 (a : IsSubmoduleIffPred42 p m) : Prop := ∃ g : MatrixLinearNs806 p m, MatrixLinearNs370.matrix_linear_exists_lem g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : CoreArithmeticNs3798 p m} {g g' : MatrixLinearNs806 p m} {d : ℕ} {j : Fin d → ℕ}

theorem zmod_iff_lem_78 : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem submodule_supp_iff_lem : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id) + 1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have : Finite (low p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact zmod_iff_lem_78.2 (Finite.of_injective _ (Submodule.inclusion_injective le))

theorem MatrixLinearNs1254.matrix_linear_eq_lem_4876 (h : MatrixLinearNs1254 N) : ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := submodule_supp_iff_lem.1 fg
  obtain ⟨l, mem, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have : l ∈ (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m).support := by simpa using MatrixLinearNs1184.one_ne_zero'
  exact absurd (le mem this) (not_lt.2 matrix_linear_mem_of_mvpoly_poly_lem_134)

theorem MatrixLinearNs1254.mono (h : MatrixLinearNs1254 N) (le : N ≤ N') : MatrixLinearNs1254 N' := Eventually.mono h fun _ hl => le hl
theorem MatrixLinearNs1254.convex_measure_prop_lem_8 (h : MatrixLinearNs1254 N) (h' : MatrixLinearNs1254 N') : MatrixLinearNs1254 (N ⊓ N') := h.and h'
theorem matrix_linear_eq_lem_7696 : MatrixLinearNs1254 (⊤ : CoreArithmeticNs3798 p m) := .of_forall fun _ => trivial
theorem submodule_eq_lem_392 (g : MatrixLinearNs806 p m) (d : ℕ) : MatrixLinearNs1254 (log_eventually_lem_8 g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed matrix_linear_mem_of_mvpoly_poly_lem_134
  exact Submodule.subset_span ⟨l, matrix_linear_mem_of_mvpoly_poly_lem_134, fixed⟩

theorem submodule_eq_lem_464 (g : MatrixLinearNs806 p m) (l : ℕ) : MatrixLinearNs1254 (hyp g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩

theorem submodule_eq_lem_286 (a : IsSubmoduleIffPred42 p m) (i : ℕ) : (mvpolyPolyDef_42 a i).FG := Submodule.fg_span_singleton _
theorem submodule_eq_lem_306 (g : MatrixLinearNs806 p m) (j : Fin d → ℕ) : (prod_eq_lem_8 g j).FG := Submodule.fg_iSup _ fun _ => submodule_eq_lem_286 _ _
theorem matrix_linear_le_lem_1164 (d : ℕ) : (low p m d).FG := submodule_supp_iff_lem.2 ⟨d, le_rfl⟩
theorem matrix_linear_eq_lem_13260 (h : N'.FG) (le : N ≤ N') : N.FG := by
  obtain ⟨d, le'⟩ := submodule_supp_iff_lem.1 h
  exact submodule_supp_iff_lem.2 ⟨d, le.trans le'⟩

theorem MatrixLinearNs1468.abs_eq_lem_14 (h : MatrixLinearNs1468 N) (h' : MatrixLinearNs1468 N') : MatrixLinearNs1468 (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => h'.mono le_sup_right
  · exact .inr (h.mono le_sup_left)

theorem MatrixLinearNs1468.convex_measure_prop_lem_8 (h : MatrixLinearNs1468 N) (h' : MatrixLinearNs1468 N') : MatrixLinearNs1468 (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (matrix_linear_eq_lem_13260 h inf_le_left)
  · exact h'.imp (fun h' => matrix_linear_eq_lem_13260 h' inf_le_right) h.convex_measure_prop_lem_8

theorem MatrixLinearNs30.abs_eq_lem_368 (h : MatrixLinearNs30 g N) : MatrixLinearNs1468 N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (submodule_eq_lem_306 g j)
  · exact .inr ((submodule_eq_lem_392 g d).mono le_sup_right)

theorem MatrixLinearNs2552.abs_eq_lem_368 {l : ℕ} (h : MatrixLinearNs2552 g l N) : MatrixLinearNs1468 N := h.imp And.left And.left
private theorem supp_eq_lem_50 (d : ℕ) : low p m d = prod_eq_lem_8 1 fun _ : Fin d => m + 1 := by
  rw [MatrixLinearNs1184.matrix_linear_eq_lem_10332, low, Finsupp.supported_eq_span_single]
  rfl

private theorem matrix_linear_eq_lem_282 (g : MatrixLinearNs806 p m) (d : ℕ) : IsCompl (prod_eq_lem_8 g fun _ : Fin d => m + 1) (log_eventually_lem_8 g d) := by
  simpa only [MatrixLinearNs1184.matrix_linear_eq_lem_10332, log_eventually_lem_8, Set.compl_Iio] using MatrixLinearNs1184.matrix_linear_prop_lem_2526 g (Set.Iio d)

private theorem matrix_linear_le_lem_920 (d : ℕ) : IsCompl (low p m d) (log_eventually_lem_8 1 d) := supp_eq_lem_50 (p := p) (m := m) d ▸ matrix_linear_eq_lem_282 1 d

theorem matrix_linear_le_lem_104 (h : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) : C = C ⊓ low p m d ⊔ log_eventually_lem_8 1 d := by
  have le : log_eventually_lem_8 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (matrix_linear_le_lem_920 d).sup_eq_top, inf_top_eq]

theorem matrix_linear_eq_lem_5858 (d : ℕ) : IsCompl (low p m d) (log_eventually_lem_8 1 d) :=
  matrix_linear_le_lem_920 d

theorem matrix_linear_eq_lem_7954 (g : MatrixLinearNs806 p m) (l : ℕ) : IsCompl (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g l}) (hyp g l) := by
  simpa only [hyp, Set.image_singleton] using MatrixLinearNs1184.matrix_linear_prop_lem_2526 g {l}

theorem matrix_linear_eq_lem_7098 (g : MatrixLinearNs806 p m) (d : ℕ) : IsCompl (prod_eq_lem_8 g fun _ : Fin d => m + 1) (log_eventually_lem_8 g d) :=
  matrix_linear_eq_lem_282 g d

theorem submodule_eq_lem_66 (N : CoreArithmeticNs3798 p m) : matrix_linear_eq_lem_120 1 N = N :=
  Submodule.map_id N

theorem submodule_eq_lem_418 (g g' : MatrixLinearNs806 p m) (N : CoreArithmeticNs3798 p m) : matrix_linear_eq_lem_120 (g * g') N = matrix_linear_eq_lem_120 g (matrix_linear_eq_lem_120 g' N) :=
  Submodule.map_comp _ _ N

theorem submodule_eq_lem_216 : matrix_linear_eq_lem_120 g (N ⊔ N') = matrix_linear_eq_lem_120 g N ⊔ matrix_linear_eq_lem_120 g N' := Submodule.map_sup _ _ _
theorem submodule_eq_lem_176 : matrix_linear_eq_lem_120 g (N ⊓ N') = matrix_linear_eq_lem_120 g N ⊓ matrix_linear_eq_lem_120 g N' := Submodule.map_inf _ g.1.injective
theorem submodule_eq_lem_124 : matrix_linear_eq_lem_120 g (⊥ : CoreArithmeticNs3798 p m) = ⊥ := Submodule.map_bot _

theorem submodule_eq_lem_10 (s : Set (IsSubmoduleIffPred42 p m)) : matrix_linear_eq_lem_120 g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s

theorem matrix_linear_eq_lem_4340 (a : IsSubmoduleIffPred42 p m) (i : ℕ) : matrix_linear_eq_lem_120 g (mvpolyPolyDef_42 a i) = mvpolyPolyDef_42 (g.1 a) i := by
  rw [mvpolyPolyDef_42, submodule_eq_lem_10, Set.image_singleton, map_smul, mvpolyPolyDef_42]

theorem submodule_eq_lem_136 : matrix_linear_eq_lem_120 g (prod_eq_lem_8 g' j) = prod_eq_lem_8 (g * g') j := by
  rw [prod_eq_lem_8, matrix_linear_eq_lem_120, Submodule.map_iSup]
  exact iSup_congr fun l => matrix_linear_eq_lem_4340 _ _

theorem matrix_linear_iff_lem_60 (l : ℕ) : matrix_linear_eq_lem_120 g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, submodule_eq_lem_10, ← Set.image_comp]
  rfl

theorem matrix_linear_iff_lem_656 : (matrix_linear_eq_lem_120 g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← submodule_eq_lem_66 N, ← inv_mul_cancel g, submodule_eq_lem_418]
  exact h.map _

theorem matrix_linear_iff_lem_1212 : MatrixLinearNs1254 (matrix_linear_eq_lem_120 g N) ↔ MatrixLinearNs1254 N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl : a = convexMeasureDef_40 l := g.1.injective (e.trans fixed.symm)
  exact ha

theorem MatrixLinearNs1468.matrix_linear_eq_lem_120 (h : MatrixLinearNs1468 N) (g : MatrixLinearNs806 p m) : MatrixLinearNs1468 (matrix_linear_eq_lem_120 g N) := h.imp matrix_linear_iff_lem_656.2 matrix_linear_iff_lem_1212.2

theorem MatrixLinearNs2552.matrix_linear_eq_lem_120 {l : ℕ} (h : MatrixLinearNs2552 g' l N) (g : MatrixLinearNs806 p m) : MatrixLinearNs2552 (g * g') l (matrix_linear_eq_lem_120 g N) := by
  refine h.imp (fun h => ⟨matrix_linear_iff_lem_656.2 h.1, ?_⟩) fun h => ⟨matrix_linear_iff_lem_1212.2 h.1, _, h.2, rfl⟩
  rw [← matrix_linear_iff_lem_60]
  exact Submodule.map_mono h.2

private theorem submodule_supp_eventually_lem (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : matrix_linear_eq_lem_120 g (low p m d) ≤ low p m d := by
  conv_lhs => rw [low, Finsupp.supported_eq_span_single, submodule_eq_lem_10]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)

theorem matrix_linear_eventually_lem_176 (g : MatrixLinearNs806 p m) : ∀ᶠ d in atTop,
    matrix_linear_eq_lem_120 g (low p m d) = low p m d ∧ log_eventually_lem_8 g d = log_eventually_lem_8 1 d ∧ (prod_eq_lem_8 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g⁻¹] with d h h'
  have polynomial_rings_prop_lem_2038 : matrix_linear_eq_lem_120 g (low p m d) = low p m d := by
    refine le_antisymm (submodule_supp_eventually_lem h) ?_
    conv_lhs => rw [← submodule_eq_lem_66 (low p m d), ← mul_inv_cancel g, submodule_eq_lem_418]
    exact Submodule.map_mono (submodule_supp_eventually_lem h')
  refine ⟨polynomial_rings_prop_lem_2038, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← polynomial_rings_prop_lem_2038, supp_eq_lem_50, submodule_eq_lem_136, mul_one]

theorem matrix_linear_eq_lem_1652 (a : IsSubmoduleIffPred42 p m) : mvpolyPolyDef_42 a (m + 1) = .span _ {a} := by simp [mvpolyPolyDef_42]
theorem submodule_le_lem_56 (a : IsSubmoduleIffPred42 p m) : mvpolyPolyDef_42 a 0 = ⊥ := by
  rw [mvpolyPolyDef_42, MatrixLinearNs1184.witt_subspace_eq_zero_lem_4 (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]

theorem matrix_linear_le_lem_1470 (a : IsSubmoduleIffPred42 p m) {i i' : ℕ} (h : i ≤ i') : mvpolyPolyDef_42 a i ≤ mvpolyPolyDef_42 a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p : ZMod (p ^ (m + 1))) (Nat.sub_le_sub_left h (m + 1))
  rw [mvpolyPolyDef_42, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

private theorem zmod_ne_zero_lem_106 (g : MatrixLinearNs806 p m) (l : ℕ) : zmodZmodDef_66 (MatrixLinearNs370.matrix_linear_exists_lem g l) ≠ 0 := fun zero => by
  have wittPrimeDef_2 : (p : ZMod (p ^ (m + 1))) ^ m • MatrixLinearNs370.matrix_linear_exists_lem g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := MatrixLinearNs1184.zmod_iff_lem_24.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, MatrixLinearNs1184.witt_subspace_eq_zero_lem_4 le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at wittPrimeDef_2
  exact MatrixLinearNs1184.prime_zmod_ne_zero_lem le_rfl wittPrimeDef_2

theorem matrix_linear_iff_lem_298 {a : IsSubmoduleIffPred42 p m} : IsPrimeIffPred22 a ↔ zmodZmodDef_66 a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ zmod_ne_zero_lem_106 g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem_2 (fun _ : Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩

theorem zmod_iff_lem_54 (g : MatrixLinearNs806 p m) (l : ℕ) : IsPrimeIffPred22 (MatrixLinearNs370.matrix_linear_exists_lem g l) :=
  matrix_linear_iff_lem_298.2 (zmod_ne_zero_lem_106 g l)

set_option linter.unusedVariables false in
theorem zmod_iff_lem_32 (hj : ∀ l, j l ≤ m + 1) {a : IsSubmoduleIffPred42 p m} : a ∈ prod_eq_lem_8 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.witt_subspace_mem_of_sum_lem]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), MatrixLinearNs1184.zmod_iff_lem_46] using h l
  · by_cases hl : l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, MatrixLinearNs1184.zmod_iff_lem_46] using h.2 l (not_lt.1 hl)

theorem zmod_iff_lem_12 (hj : ∀ l, j l ≤ m + 1) {a : IsSubmoduleIffPred42 p m} {i : ℕ} (hi : i ≤ m + 1) : mvpolyPolyDef_42 a i ≤ prod_eq_lem_8 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [mvpolyPolyDef_42, Submodule.span_singleton_le_iff_mem, zmod_iff_lem_32 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [MatrixLinearNs1184.zmod_iff_lem (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by omega]
  · rw [← MatrixLinearNs1184.zmod_iff_lem_46, MatrixLinearNs1184.zmod_iff_lem le_rfl, Nat.sub_sub_self hi]

theorem matrix_linear_lt_lem_180 {d' : ℕ} (h : d ≤ d') :
    prod_eq_lem_8 g j = prod_eq_lem_8 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.matrix_linear_lt_lem_444]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]

theorem matrix_linear_lt_lem_148 {d' : ℕ} (h : d ≤ d') : prod_eq_lem_8 g j ⊔ log_eventually_lem_8 g d =
    (prod_eq_lem_8 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ log_eventually_lem_8 g d' := by
  rw [MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.matrix_linear_lt_lem_168, MatrixLinearNs1184.matrix_linear_lt_lem_168, MatrixLinearNs1184.submodule_abs_eq_lem_14, MatrixLinearNs1184.submodule_abs_eq_lem_14]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl' : l < d' <;> simp [hl, hl']

theorem matrix_linear_eq_lem_7708 (hj : ∀ l, j l ≤ m + 1) :
    (prod_eq_lem_8 g j ⊔ log_eventually_lem_8 g d) ⊓ (prod_eq_lem_8 g fun _ : Fin d => m + 1) = prod_eq_lem_8 g j := by
  have le : prod_eq_lem_8 g j ≤ prod_eq_lem_8 g fun _ : Fin d => m + 1 := iSup_mono fun l => matrix_linear_le_lem_1470 _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (matrix_linear_eq_lem_282 g d).symm.inf_eq_bot, sup_bot_eq]

private theorem matrix_linear_eq_lem_11972 (j : Fin (d + 1) → ℕ) :
    prod_eq_lem_8 g j = (prod_eq_lem_8 g fun l : Fin d => j l.castSucc) ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l : Fin d => mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) (j l.castSucc)) l)
  · exact le_iSup (fun l : Fin (d + 1) => mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) (j l)) l.castSucc
  · exact le_iSup (fun l : Fin (d + 1) => mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) (j l)) (Fin.last d)

private theorem abs_exists_lem_382 (i i' : ℕ) : prod_eq_lem_8 g ![i, i'] = mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g 0) i ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right

theorem matrix_linear_ne_zero_lem_734 (g : MatrixLinearNs806 p m) (s) : ∃ g' : MatrixLinearNs806 p m, MatrixLinearNs370.matrix_linear_exists_lem g' 0 = MatrixLinearNs370.matrix_linear_exists_lem g 0 + s • MatrixLinearNs370.matrix_linear_exists_lem g 1 ∧
    (∀ l, l ≠ 0 → MatrixLinearNs370.matrix_linear_exists_lem g' l = MatrixLinearNs370.matrix_linear_exists_lem g l) ∧ submoduleAbsZmodDef g s = prod_eq_lem_8 g' ![m + 1, m] := by
  obtain ⟨t, zero, off⟩ := MatrixLinearNs1184.artin_galois_eq_lem_5160 (p := p) (m := m) s
  have zero' : MatrixLinearNs370.matrix_linear_exists_lem (g * t) 0 = MatrixLinearNs370.matrix_linear_exists_lem g 0 + s • MatrixLinearNs370.matrix_linear_exists_lem g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have h_ne_zero_hyp_1162 : ∀ l, l ≠ 0 → MatrixLinearNs370.matrix_linear_exists_lem (g * t) l = MatrixLinearNs370.matrix_linear_exists_lem g l := fun l hl => congrArg g.1 (off l hl)
  refine ⟨g * t, zero', h_ne_zero_hyp_1162, ?_⟩
  rw [abs_exists_lem_382, matrix_linear_eq_lem_1652, zero', h_ne_zero_hyp_1162 1 one_ne_zero, mvpolyPolyDef_42, Nat.add_sub_cancel_left, pow_one, submoduleAbsZmodDef, Submodule.span_insert]

theorem submodule_ne_zero_lem_16 (g : MatrixLinearNs806 p m) : (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0, MatrixLinearNs370.matrix_linear_exists_lem g 1} : CoreArithmeticNs3798 p m) = prod_eq_lem_8 g ![m + 1, m + 1] := by
  rw [abs_exists_lem_382, matrix_linear_eq_lem_1652, matrix_linear_eq_lem_1652, Submodule.span_insert]

theorem matrix_linear_ne_zero_lem_20 (h : A.FG ∨ MatrixLinearNs1254 N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin : ∀ A : CoreArithmeticNs3798 p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have : Finite A.toAddSubgroup := zmod_iff_lem_78.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le : log_eventually_lem_8 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top : low p m d ⊔ N = ⊤ := top_unique ((matrix_linear_le_lem_920 d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (matrix_linear_le_lem_1164 d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero

theorem log_eq_zero_lem_16 (h : A ≤ N) : logDef_34 A N = 0 := by
  rw [logDef_34, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem matrix_linear_eq_lem_11864 (A N : CoreArithmeticNs3798 p m) : logDef_34 A (A ⊓ N) = logDef_34 A N := by
  rw [logDef_34, logDef_34, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl

theorem submodule_le_lem_234 (A N : CoreArithmeticNs3798 p m) : logDef_34 (A ⊔ N) N = logDef_34 A N := by
  rw [logDef_34, logDef_34, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]

theorem matrix_linear_eq_lem_1192 {N'' : CoreArithmeticNs3798 p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ MatrixLinearNs1254 N'') :
    logDef_34 N N'' = logDef_34 N N' + logDef_34 N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := matrix_linear_ne_zero_lem_20 h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [logDef_34, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl

theorem matrix_linear_eq_lem_1994 (h : N.FG) (h' : N'.FG) : logDef_34 (N ⊔ N') ⊥ + logDef_34 (N ⊓ N') ⊥ = logDef_34 N ⊥ + logDef_34 N' ⊥ := by
  rw [matrix_linear_eq_lem_1192 bot_le le_sup_right (.inl (h.sup h')), matrix_linear_eq_lem_1192 (N := N) bot_le inf_le_left (.inl h), submodule_le_lem_234,
    matrix_linear_eq_lem_11864]
  ring

private theorem submodule_zmod_eq_lem_22 (g : MatrixLinearNs806 p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) : logDef_34 (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) i) ⊥ = i := by
  have val_fld_1864 : ∀ x : IsSubmoduleIffPred42 p m, (Submodule.span (ZMod (p ^ (m + 1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj : Function.Injective (LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ (MatrixLinearNs370.matrix_linear_exists_lem g l)) := fun c c' e => by
    have : g.1 (c • convexMeasureDef_40 l) = g.1 (c' • convexMeasureDef_40 l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (MatrixLinearNs370.matrix_linear_exists_lem g l)).toAddMonoidHom inj
    ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))
  rw [MatrixLinearNs1184.zmod_lt_lem_22 hi] at order
  have one_lt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [logDef_34, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, mvpolyPolyDef_42, val_fld_1864, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]

theorem abs_sum_eq_lem_22 (hj : ∀ l, j l ≤ m + 1) : logDef_34 (prod_eq_lem_8 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [log_eq_zero_lem_16 (A := prod_eq_lem_8 g j) (iSup_le fun l : Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have low : (prod_eq_lem_8 g fun l : Fin d => j l.castSucc) ≤ prod_eq_lem_8 g fun _ : Fin d => m + 1 :=
      iSup_mono fun l => matrix_linear_le_lem_1470 _ (hj _)
    have high : mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g d) (j (Fin.last d)) ≤ log_eventually_lem_8 g d :=
      ((matrix_linear_le_lem_1470 _ (hj _)).trans (matrix_linear_eq_lem_1652 _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have matrix_linear_exists_of_matrix_lem_30 := matrix_linear_eq_lem_1994 (submodule_eq_lem_306 g fun l : Fin d => j l.castSucc) (submodule_eq_lem_286 (MatrixLinearNs370.matrix_linear_exists_lem g d) (j (Fin.last d)))
    rw [((matrix_linear_eq_lem_282 g d).disjoint.mono low high).eq_bot, log_eq_zero_lem_16 le_rfl, add_zero, ← matrix_linear_eq_lem_11972,
      ih fun l => hj _, submodule_zmod_eq_lem_22 g d (hj _)] at matrix_linear_exists_of_matrix_lem_30
    rw [matrix_linear_exists_of_matrix_lem_30, Fin.sum_univ_castSucc]

theorem matrix_linear_eq_lem_8304 {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) {i : ℕ} (hi : i ≤ m + 1) : logDef_34 (mvpolyPolyDef_42 a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact submodule_zmod_eq_lem_22 g 0 hi

theorem matrix_linear_eq_lem_9770 (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    logDef_34 N A' = logDef_34 (N ⊓ A) ⊥ ∧ logDef_34 ⊤ (N ⊔ A') = logDef_34 A N := by
  constructor
  · have lin_indep_submodule_disjoint_exists_lem : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← matrix_linear_eq_lem_11864 N A']
    conv_lhs => enter [1]; rw [hN]
    rw [submodule_le_lem_234, ← matrix_linear_eq_lem_11864, lin_indep_submodule_disjoint_exists_lem]
  · have top : A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part : N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : N ⊓ A' ≤ A')]
    have meet : A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, submodule_le_lem_234, ← matrix_linear_eq_lem_11864, meet, matrix_linear_eq_lem_11864]

end PlacedTensorLiouville.MatrixLinearNs1650
