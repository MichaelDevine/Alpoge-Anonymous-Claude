module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
import Proofs.MatrixLinear.MatrixLinearNs1184CombinatoricsGraph2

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

private theorem supp_zmod_eq_lem_4 (d : ℕ) : low p m d = .span _ (convexMeasureDef_40 '' Set.Iio d) :=
  Finsupp.supported_eq_span_single (ZMod (p ^ (m + 1))) (Set.Iio d)

private theorem supp_eq_lem_50 (d : ℕ) : low p m d = prod_eq_lem_8 1 fun _ : Fin d => m + 1 := by
  rw [MatrixLinearNs1184.matrix_linear_eq_lem_10332, supp_zmod_eq_lem_4]
  rfl

theorem matrix_linear_le_lem_1164 (d : ℕ) : (low p m d).FG := by
  rw [supp_zmod_eq_lem_4]
  exact Submodule.fg_span ((Set.finite_Iio d).image _)

theorem matrix_linear_eq_lem_13260 (h : N'.FG) (le : N ≤ N') : N.FG := h.of_le le

theorem zmod_iff_lem_78 : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem submodule_supp_iff_lem : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) le⟩
  refine ⟨(s.biUnion fun a => a.support).sup id + 1, hs ▸ Submodule.span_le.2 fun a ha => ?_⟩
  refine (Finsupp.mem_supported _ _).2 fun l hl => Set.mem_Iio.2 (Nat.lt_succ_of_le ?_)
  exact Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨a, ha, hl⟩)

theorem MatrixLinearNs1254.matrix_linear_eq_lem_4876 (h : MatrixLinearNs1254 N) : ¬ N.FG := fun hN => by
  obtain ⟨d, le⟩ := submodule_supp_iff_lem.1 hN
  obtain ⟨l, hl, hd⟩ := (h.and (eventually_ge_atTop d)).exists
  have := (Finsupp.mem_supported _ _).1 (le hl)
    (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (show (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) l ≠ 0 by
      simpa using MatrixLinearNs1184.one_ne_zero' (p := p) (m := m))))
  exact absurd this (by simpa using hd)

theorem MatrixLinearNs1254.mono (h : MatrixLinearNs1254 N) (le : N ≤ N') : MatrixLinearNs1254 N' := Eventually.mono h fun _ hl => le hl

theorem MatrixLinearNs1254.convex_measure_prop_lem_8 (h : MatrixLinearNs1254 N) (h' : MatrixLinearNs1254 N') : MatrixLinearNs1254 (N ⊓ N') := (h.and h').mono fun _ hl => hl

theorem matrix_linear_eq_lem_7696 : MatrixLinearNs1254 (⊤ : CoreArithmeticNs3798 p m) := Eventually.of_forall fun _ => Submodule.mem_top

private theorem matrix_linear_eventually_lem_90 (g : MatrixLinearNs806 p m) : ∀ᶠ l in atTop, MatrixLinearNs370.matrix_linear_exists_lem g l = convexMeasureDef_40 l := g.2

theorem submodule_eq_lem_392 (g : MatrixLinearNs806 p m) (d : ℕ) : MatrixLinearNs1254 (log_eventually_lem_8 g d) := by
  filter_upwards [matrix_linear_eventually_lem_90 g, eventually_ge_atTop d] with l h hl
  exact h ▸ Submodule.subset_span ⟨l, hl, rfl⟩

theorem submodule_eq_lem_464 (g : MatrixLinearNs806 p m) (l : ℕ) : MatrixLinearNs1254 (hyp g l) := by
  filter_upwards [matrix_linear_eventually_lem_90 g, eventually_ne_atTop l] with k h hk
  exact h ▸ Submodule.subset_span ⟨k, hk, rfl⟩

theorem submodule_eq_lem_286 (a : IsSubmoduleIffPred42 p m) (i : ℕ) : (mvpolyPolyDef_42 a i).FG := Submodule.fg_span_singleton _

theorem submodule_eq_lem_306 (g : MatrixLinearNs806 p m) (j : Fin d → ℕ) : (prod_eq_lem_8 g j).FG :=
  Submodule.fg_iSup _ fun _ => submodule_eq_lem_286 _ _

theorem MatrixLinearNs1468.abs_eq_lem_14 (h : MatrixLinearNs1468 N) (h' : MatrixLinearNs1468 N') : MatrixLinearNs1468 (N ⊔ N') := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact Or.inl (h.sup h')
    · exact Or.inr (h'.mono le_sup_right)
  · exact Or.inr (h.mono le_sup_left)

theorem MatrixLinearNs1468.convex_measure_prop_lem_8 (h : MatrixLinearNs1468 N) (h' : MatrixLinearNs1468 N') : MatrixLinearNs1468 (N ⊓ N') := by
  rcases h with h | h
  · exact Or.inl (matrix_linear_eq_lem_13260 h inf_le_left)
  · rcases h' with h' | h'
    · exact Or.inl (matrix_linear_eq_lem_13260 h' inf_le_right)
    · exact Or.inr (h.convex_measure_prop_lem_8 h')

theorem MatrixLinearNs30.abs_eq_lem_368 (h : MatrixLinearNs30 g N) : MatrixLinearNs1468 N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact Or.inl (submodule_eq_lem_306 g j)
  · exact Or.inr ((submodule_eq_lem_392 g d).mono le_sup_right)

theorem MatrixLinearNs2552.abs_eq_lem_368 {l : ℕ} (h : MatrixLinearNs2552 g l N) : MatrixLinearNs1468 N := h.imp And.left And.left

theorem matrix_linear_eq_lem_7098 (g : MatrixLinearNs806 p m) (d : ℕ) :
    IsCompl (prod_eq_lem_8 g fun _ : Fin d => m + 1) (log_eventually_lem_8 g d) := by
  rw [MatrixLinearNs1184.matrix_linear_eq_lem_10332, log_eventually_lem_8, ← Set.compl_Iio]
  exact MatrixLinearNs1184.matrix_linear_prop_lem_2526 g _

theorem matrix_linear_eq_lem_5858 (d : ℕ) : IsCompl (low p m d) (log_eventually_lem_8 1 d) := by
  rw [supp_eq_lem_50]
  exact matrix_linear_eq_lem_7098 1 d

theorem matrix_linear_le_lem_104 (h : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) : C = C ⊓ low p m d ⊔ log_eventually_lem_8 1 d := by
  have le : log_eventually_lem_8 1 d ≤ C := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl
  rw [inf_sup_assoc_of_le _ le, (matrix_linear_eq_lem_5858 d).sup_eq_top, inf_top_eq]

theorem matrix_linear_eq_lem_7954 (g : MatrixLinearNs806 p m) (l : ℕ) :
    IsCompl (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g l}) (hyp g l) := by
  simpa [Set.image_singleton, hyp] using MatrixLinearNs1184.matrix_linear_prop_lem_2526 g {l}

theorem submodule_eq_lem_66 (N : CoreArithmeticNs3798 p m) : matrix_linear_eq_lem_120 1 N = N := Submodule.map_id N

theorem submodule_eq_lem_418 (g g' : MatrixLinearNs806 p m) (N : CoreArithmeticNs3798 p m) : matrix_linear_eq_lem_120 (g * g') N = matrix_linear_eq_lem_120 g (matrix_linear_eq_lem_120 g' N) :=
  Submodule.map_comp _ _ N

theorem submodule_eq_lem_216 : matrix_linear_eq_lem_120 g (N ⊔ N') = matrix_linear_eq_lem_120 g N ⊔ matrix_linear_eq_lem_120 g N' := Submodule.map_sup _ _ _

theorem submodule_eq_lem_176 : matrix_linear_eq_lem_120 g (N ⊓ N') = matrix_linear_eq_lem_120 g N ⊓ matrix_linear_eq_lem_120 g N' := Submodule.map_inf _ g.1.injective

theorem submodule_eq_lem_124 : matrix_linear_eq_lem_120 g (⊥ : CoreArithmeticNs3798 p m) = ⊥ := Submodule.map_bot _

theorem submodule_eq_lem_10 (s : Set (IsSubmoduleIffPred42 p m)) : matrix_linear_eq_lem_120 g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ _

theorem matrix_linear_eq_lem_4340 (a : IsSubmoduleIffPred42 p m) (i : ℕ) : matrix_linear_eq_lem_120 g (mvpolyPolyDef_42 a i) = mvpolyPolyDef_42 (g.1 a) i := by
  rw [mvpolyPolyDef_42, submodule_eq_lem_10, Set.image_singleton, mvpolyPolyDef_42, map_smul]

theorem submodule_eq_lem_136 : matrix_linear_eq_lem_120 g (prod_eq_lem_8 g' j) = prod_eq_lem_8 (g * g') j := by
  rw [matrix_linear_eq_lem_120, prod_eq_lem_8, Submodule.map_iSup]
  exact iSup_congr fun l => matrix_linear_eq_lem_4340 _ _

theorem matrix_linear_iff_lem_60 (l : ℕ) : matrix_linear_eq_lem_120 g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, submodule_eq_lem_10, Set.image_image]
  rfl

private theorem norm_exists_lem_180 (N : CoreArithmeticNs3798 p m) : matrix_linear_eq_lem_120 g⁻¹ (matrix_linear_eq_lem_120 g N) = N := by
  rw [← submodule_eq_lem_418, inv_mul_cancel, submodule_eq_lem_66]

theorem matrix_linear_iff_lem_656 : (matrix_linear_eq_lem_120 g N).FG ↔ N.FG :=
  ⟨fun h => norm_exists_lem_180 (g := g) N ▸ h.map _, fun h => h.map _⟩

theorem matrix_linear_iff_lem_1212 : MatrixLinearNs1254 (matrix_linear_eq_lem_120 g N) ↔ MatrixLinearNs1254 N := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, matrix_linear_eventually_lem_90 g] with l hl hg
    have := (Submodule.mem_map_equiv _).1 hl
    rwa [g.1.symm_apply_eq.2 hg.symm] at this
  · filter_upwards [h, matrix_linear_eventually_lem_90 g] with l hl hg
    exact hg ▸ Submodule.mem_map_of_mem hl

theorem MatrixLinearNs1468.matrix_linear_eq_lem_120 (h : MatrixLinearNs1468 N) (g : MatrixLinearNs806 p m) : MatrixLinearNs1468 (matrix_linear_eq_lem_120 g N) := h.imp matrix_linear_iff_lem_656.2 matrix_linear_iff_lem_1212.2

theorem MatrixLinearNs2552.matrix_linear_eq_lem_120 {l : ℕ} (h : MatrixLinearNs2552 g' l N) (g : MatrixLinearNs806 p m) : MatrixLinearNs2552 (g * g') l (matrix_linear_eq_lem_120 g N) := by
  rcases h with ⟨hf, le⟩ | ⟨hc, mem⟩
  · exact Or.inl ⟨matrix_linear_iff_lem_656.2 hf, matrix_linear_iff_lem_60 (g := g) l ▸ Submodule.map_mono le⟩
  · exact Or.inr ⟨matrix_linear_iff_lem_1212.2 hc, Submodule.mem_map_of_mem mem⟩

private theorem submodule_supp_eventually_lem (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : matrix_linear_eq_lem_120 g (low p m d) ≤ low p m d := by
  rw [supp_zmod_eq_lem_4, submodule_eq_lem_10, Submodule.span_le, Set.image_image, ← supp_zmod_eq_lem_4]
  rintro _ ⟨l, hl, rfl⟩
  exact (Finsupp.mem_supported (ZMod (p ^ (m + 1))) _).2 fun k hk =>
    Set.mem_Iio.2 (Finset.mem_range.1 (h.2 l hl (by simpa using hk)))

theorem matrix_linear_eventually_lem_176 (g : MatrixLinearNs806 p m) : ∀ᶠ d in atTop,
    matrix_linear_eq_lem_120 g (low p m d) = low p m d ∧ log_eventually_lem_8 g d = log_eventually_lem_8 1 d ∧
      (prod_eq_lem_8 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g⁻¹] with d h h'
  have keep : matrix_linear_eq_lem_120 g (low p m d) = low p m d := le_antisymm (submodule_supp_eventually_lem h) <| calc
    low p m d = matrix_linear_eq_lem_120 g (matrix_linear_eq_lem_120 g⁻¹ (low p m d)) := by rw [← submodule_eq_lem_418, mul_inv_cancel, submodule_eq_lem_66]
    _ ≤ matrix_linear_eq_lem_120 g (low p m d) := Submodule.map_mono (submodule_supp_eventually_lem h')
  refine ⟨keep, ?_, ?_⟩
  · rw [log_eventually_lem_8, log_eventually_lem_8]
    refine congrArg _ (Set.image_congr fun l hl => ?_)
    exact (h.1 l hl).trans rfl
  · rw [MatrixLinearNs1184.matrix_linear_eq_lem_10332, ← keep, supp_zmod_eq_lem_4, submodule_eq_lem_10, Set.image_image]

theorem matrix_linear_eq_lem_1652 (a : IsSubmoduleIffPred42 p m) : mvpolyPolyDef_42 a (m + 1) = .span _ {a} := by simp [mvpolyPolyDef_42]

theorem submodule_le_lem_56 (a : IsSubmoduleIffPred42 p m) : mvpolyPolyDef_42 a 0 = ⊥ := by
  rw [mvpolyPolyDef_42, Nat.sub_zero, MatrixLinearNs1184.witt_subspace_eq_zero_lem_4 le_rfl, zero_smul, Submodule.span_singleton_eq_bot.2 rfl]

theorem matrix_linear_le_lem_1470 (a : IsSubmoduleIffPred42 p m) {i i' : ℕ} (h : i ≤ i') : mvpolyPolyDef_42 a i ≤ mvpolyPolyDef_42 a i' := by
  rw [mvpolyPolyDef_42, mvpolyPolyDef_42, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  exact ⟨(p : ZMod (p ^ (m + 1))) ^ (m + 1 - i - (m + 1 - i')), by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel (by omega)]⟩

private theorem zmod_ne_zero_lem_106 (g : MatrixLinearNs806 p m) (l : ℕ) : zmodZmodDef_66 (MatrixLinearNs370.matrix_linear_exists_lem g l) ≠ 0 := fun h => by
  have hz : (p : ZMod (p ^ (m + 1))) ^ m • MatrixLinearNs370.matrix_linear_exists_lem g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := MatrixLinearNs1184.zmod_iff_lem_24.1 (by simpa [zmodZmodDef_66] using congrArg (· k) h)
    rw [Finsupp.smul_apply, smul_eq_mul, hc, ← mul_assoc, ← pow_succ, MatrixLinearNs1184.witt_subspace_eq_zero_lem_4 le_rfl,
      zero_mul, Finsupp.zero_apply]
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at hz
  exact MatrixLinearNs1184.prime_zmod_ne_zero_lem le_rfl hz

theorem matrix_linear_iff_lem_298 {a : IsSubmoduleIffPred42 p m} : IsPrimeIffPred22 a ↔ zmodZmodDef_66 a ≠ 0 :=
  ⟨fun ⟨g, e⟩ => e ▸ zmod_ne_zero_lem_106 g 0, fun ha => (zmod_eq_of_lin_indep_lem_2 ![a]
    (linearIndependent_unique_iff.2 (by simpa using ha)) Fin.valEmbedding).imp fun _ h => h 0⟩

theorem zmod_iff_lem_54 (g : MatrixLinearNs806 p m) (l : ℕ) : IsPrimeIffPred22 (MatrixLinearNs370.matrix_linear_exists_lem g l) := matrix_linear_iff_lem_298.2 (zmod_ne_zero_lem_106 g l)

set_option linter.unusedVariables false in
theorem zmod_iff_lem_32 (hj : ∀ l, j l ≤ m + 1) {a : IsSubmoduleIffPred42 p m} : a ∈ prod_eq_lem_8 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.witt_subspace_mem_of_sum_lem]
  refine ⟨fun h => ⟨fun l => by simpa [l.2] using h l, fun l hl => ?_⟩, fun ⟨h, h'⟩ l => ?_⟩
  · exact MatrixLinearNs1184.zmod_iff_lem_46.1 (by simpa [not_lt.2 hl] using h l)
  · by_cases hl : l < d
    · simpa [hl] using h ⟨l, hl⟩
    · simp [hl, h' l (not_lt.1 hl)]

theorem zmod_iff_lem_12 (hj : ∀ l, j l ≤ m + 1) {a : IsSubmoduleIffPred42 p m} {i : ℕ} (hi : i ≤ m + 1) :
    mvpolyPolyDef_42 a i ≤ prod_eq_lem_8 g j ↔
      (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
        ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [mvpolyPolyDef_42, Submodule.span_singleton_le_iff_mem, zmod_iff_lem_32 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · rw [MatrixLinearNs1184.zmod_iff_lem (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by
      have := hj l; omega]
  · rw [← MatrixLinearNs1184.zmod_iff_lem_46, MatrixLinearNs1184.zmod_iff_lem le_rfl, show m + 1 - (m + 1 - i) = i by omega]

theorem matrix_linear_lt_lem_180 {d' : ℕ} (h : d ≤ d') :
    prod_eq_lem_8 g j = prod_eq_lem_8 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.matrix_linear_lt_lem_444]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

theorem matrix_linear_lt_lem_148 {d' : ℕ} (h : d ≤ d') : prod_eq_lem_8 g j ⊔ log_eventually_lem_8 g d =
    (prod_eq_lem_8 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ log_eventually_lem_8 g d' := by
  rw [MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.matrix_linear_lt_lem_168, MatrixLinearNs1184.matrix_linear_lt_lem_168,
    MatrixLinearNs1184.submodule_abs_eq_lem_14, MatrixLinearNs1184.submodule_abs_eq_lem_14]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

set_option linter.unusedVariables false in
theorem matrix_linear_eq_lem_7708 (hj : ∀ l, j l ≤ m + 1) :
    (prod_eq_lem_8 g j ⊔ log_eventually_lem_8 g d) ⊓ (prod_eq_lem_8 g fun _ : Fin d => m + 1) = prod_eq_lem_8 g j := by
  rw [MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.matrix_linear_lt_lem_168, MatrixLinearNs1184.submodule_abs_eq_lem_14, MatrixLinearNs1184.abs_eq_lem_374]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d <;> simp [h1]

private theorem abs_exists_lem_382 (i i' : ℕ) :
    prod_eq_lem_8 g ![i, i'] = mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g 0) i ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_)
    (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  fin_cases l
  · exact le_sup_left
  · exact le_sup_right

theorem matrix_linear_ne_zero_lem_734 (g : MatrixLinearNs806 p m) (s) : ∃ g' : MatrixLinearNs806 p m,
    MatrixLinearNs370.matrix_linear_exists_lem g' 0 = MatrixLinearNs370.matrix_linear_exists_lem g 0 + s • MatrixLinearNs370.matrix_linear_exists_lem g 1 ∧
      (∀ l, l ≠ 0 → MatrixLinearNs370.matrix_linear_exists_lem g' l = MatrixLinearNs370.matrix_linear_exists_lem g l) ∧ submoduleAbsZmodDef g s = prod_eq_lem_8 g' ![m + 1, m] := by
  obtain ⟨t, h0, ht⟩ := MatrixLinearNs1184.artin_galois_eq_lem_5160 (p := p) (m := m) s
  have e0 : MatrixLinearNs370.matrix_linear_exists_lem (g * t) 0 = MatrixLinearNs370.matrix_linear_exists_lem g 0 + s • MatrixLinearNs370.matrix_linear_exists_lem g 1 := by
    change g.1 (MatrixLinearNs370.matrix_linear_exists_lem t 0) = _
    rw [h0, map_add, map_smul]
  refine ⟨g * t, e0, fun l hl => congrArg g.1 (ht l hl), ?_⟩
  rw [abs_exists_lem_382, matrix_linear_eq_lem_1652, mvpolyPolyDef_42, e0,
    show MatrixLinearNs370.matrix_linear_exists_lem (g * t) 1 = _ from congrArg g.1 (ht 1 one_ne_zero),
    submoduleAbsZmodDef, Submodule.span_insert,
    show m + 1 - m = 1 by omega, pow_one]

theorem submodule_ne_zero_lem_16 (g : MatrixLinearNs806 p m) :
    (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0, MatrixLinearNs370.matrix_linear_exists_lem g 1} : CoreArithmeticNs3798 p m) = prod_eq_lem_8 g ![m + 1, m + 1] := by
  rw [abs_exists_lem_382, matrix_linear_eq_lem_1652, matrix_linear_eq_lem_1652, Submodule.span_insert]

private theorem matrix_linear_eq_lem_11740 (A N : CoreArithmeticNs3798 p m) :
    (A ⊓ N).toAddSubgroup = A.toAddSubgroup ⊓ N.toAddSubgroup := rfl

private theorem matrix_linear_ne_zero_lem_364 (h : A.FG) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have : Finite A.toAddSubgroup := zmod_iff_lem_78.1 h
  exact AddSubgroup.index_ne_zero_of_finite (H := N.toAddSubgroup.addSubgroupOf A.toAddSubgroup)

theorem matrix_linear_ne_zero_lem_20 (h : A.FG ∨ MatrixLinearNs1254 N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  rcases h with h | h
  · exact matrix_linear_ne_zero_lem_364 h
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  have le : log_eventually_lem_8 (1 : MatrixLinearNs806 p m) d ≤ N := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ hd l hl
  have top : ⊤ ≤ N ⊔ low p m d := by
    rw [← (matrix_linear_eq_lem_5858 d).sup_eq_top, sup_comm N]
    exact sup_le_sup_left le _
  have : N.toAddSubgroup.IsFiniteRelIndex (N ⊔ low p m d).toAddSubgroup := ⟨by
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
    exact matrix_linear_ne_zero_lem_364 (matrix_linear_le_lem_1164 d)⟩
  exact (AddSubgroup.isFiniteRelIndex_of_le_right _ (K := A.toAddSubgroup)
    (L := (N ⊔ low p m d).toAddSubgroup) (le_top.trans top)).relIndex_ne_zero

theorem log_eq_zero_lem_16 (h : A ≤ N) : logDef_34 A N = 0 := by
  rw [logDef_34, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem matrix_linear_eq_lem_11864 (A N : CoreArithmeticNs3798 p m) : logDef_34 A (A ⊓ N) = logDef_34 A N := by
  rw [logDef_34, logDef_34, matrix_linear_eq_lem_11740, AddSubgroup.inf_relIndex_left]

theorem submodule_le_lem_234 (A N : CoreArithmeticNs3798 p m) : logDef_34 (A ⊔ N) N = logDef_34 A N := by
  rw [logDef_34, logDef_34, Submodule.sup_toAddSubgroup, sup_comm, AddSubgroup.relIndex_sup_left]

private theorem zmod_ne_lem_10 {n : ℕ} (h : n ≠ 0) : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h

theorem matrix_linear_eq_lem_1192 {N'' : CoreArithmeticNs3798 p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ MatrixLinearNs1254 N'') :
    logDef_34 N N'' = logDef_34 N N' + logDef_34 N' N'' := by
  have a := matrix_linear_ne_zero_lem_20 (A := N') (N := N'') (h.imp (matrix_linear_eq_lem_13260 · h₂) id)
  have b := matrix_linear_ne_zero_lem_20 (A := N) (N := N') (h.imp id (·.mono h₁))
  have e := AddSubgroup.relIndex_mul_relIndex (H := N''.toAddSubgroup) (K := N'.toAddSubgroup)
    (L := N.toAddSubgroup) h₁ h₂
  rw [logDef_34, logDef_34, logDef_34, ← e, Nat.cast_mul,
    Real.logb_mul (zmod_ne_lem_10 a) (zmod_ne_lem_10 b), add_comm]

private theorem submodule_log_card_eq_lem (A : CoreArithmeticNs3798 p m) : logDef_34 A ⊥ = Real.logb p (Nat.card A) := by
  rw [logDef_34, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left]
  rfl

theorem matrix_linear_eq_lem_1994 (h : N.FG) (h' : N'.FG) :
    logDef_34 (N ⊔ N') ⊥ + logDef_34 (N ⊓ N') ⊥ = logDef_34 N ⊥ + logDef_34 N' ⊥ := by
  rw [matrix_linear_eq_lem_1192 (N := N ⊔ N') bot_le le_sup_left (Or.inl (h.sup h')),
    matrix_linear_eq_lem_1192 (N := N') (N' := N ⊓ N') bot_le inf_le_right (Or.inl h'), sup_comm N N', submodule_le_lem_234,
    inf_comm N N', matrix_linear_eq_lem_11864]
  ring

private theorem submodule_zmod_eq_lem_22 (g : MatrixLinearNs806 p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) :
    logDef_34 (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) i) ⊥ = i := by
  have e : (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) i).toAddSubgroup =
      AddSubgroup.zmultiples ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • MatrixLinearNs370.matrix_linear_exists_lem g l) := by
    refine le_antisymm (fun y hy => ?_)
      (AddSubgroup.zmultiples_le.2 (Submodule.mem_span_singleton_self _))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨r.val, ?_⟩
    change ((r.val : ℕ) : ℤ) • _ = r • _
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ZMod.natCast_zmod_val]
  have o : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • MatrixLinearNs370.matrix_linear_exists_lem g l) = p ^ i := by
    rw [← MatrixLinearNs1184.zmod_lt_lem_22 (p := p) hi]
    have ex : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • MatrixLinearNs370.matrix_linear_exists_lem g l =
        g.1.toLinearMap.toAddMonoidHom
          (Finsupp.singleAddHom l ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))) := by
      change _ = g.1 (Finsupp.single l _)
      rw [← Finsupp.smul_single_one, map_smul]
    rw [ex, addOrderOf_injective _ g.1.injective,
      addOrderOf_injective _ (Finsupp.single_injective l)]
  rw [submodule_log_card_eq_lem]
  change Real.logb p (Nat.card (mvpolyPolyDef_42 _ i).toAddSubgroup) = _
  rw [e, Nat.card_zmultiples, o, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast (Fact.out : p.Prime).one_lt), mul_one]

theorem abs_sum_eq_lem_22 (hj : ∀ l, j l ≤ m + 1) : logDef_34 (prod_eq_lem_8 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [show prod_eq_lem_8 g j = ⊥ from iSup_of_empty _, log_eq_zero_lem_16 le_rfl]; simp
  | succ d ih =>
    set A := prod_eq_lem_8 g fun l : Fin d => j l.castSucc
    set B := mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g d) (j (Fin.last d))
    have e : prod_eq_lem_8 g j = A ⊔ B := by
      refine le_antisymm (iSup_le fun l => ?_)
        (sup_le (iSup_le fun l => le_iSup_of_le l.castSucc le_rfl)
          (le_iSup_of_le (Fin.last d) le_rfl))
      refine Fin.lastCases le_sup_right (fun l => le_sup_left.trans' (le_iSup_of_le l le_rfl)) l
    have hA : A ≤ prod_eq_lem_8 g fun _ : Fin d => m + 1 := by
      change prod_eq_lem_8 g (fun l : Fin d => j l.castSucc) ≤ _
      rw [MatrixLinearNs1184.matrix_linear_lt_lem_444, MatrixLinearNs1184.matrix_linear_lt_lem_444]
      exact MatrixLinearNs1184.matrix_linear_le_lem_2376 fun l => by split_ifs <;> omega
    have lin_indep_submodule_disjoint_exists_lem : A ⊓ B = ⊥ := eq_bot_iff.2 <| (matrix_linear_eq_lem_7098 g d).inf_eq_bot ▸ inf_le_inf hA
      ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨d, Set.mem_Ici.2 le_rfl, rfl⟩)))
    have := matrix_linear_eq_lem_1994 (N := A) (N' := B) (submodule_eq_lem_306 g _) (submodule_eq_lem_286 _ _)
    rw [← e, lin_indep_submodule_disjoint_exists_lem, log_eq_zero_lem_16 le_rfl, add_zero] at this
    rw [this, Fin.sum_univ_castSucc, ← ih fun l => hj _, ← submodule_zmod_eq_lem_22 g d (hj _)]

theorem matrix_linear_eq_lem_8304 {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) {i : ℕ} (hi : i ≤ m + 1) : logDef_34 (mvpolyPolyDef_42 a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact submodule_zmod_eq_lem_22 g 0 hi

theorem matrix_linear_eq_lem_9770 (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    logDef_34 N A' = logDef_34 (N ⊓ A) ⊥ ∧ logDef_34 ⊤ (N ⊔ A') = logDef_34 A N := by
  have lin_indep_submodule_disjoint_exists_lem : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
  have key : A ⊓ (N ⊔ A') = A ⊓ N := by
    have e : N ⊔ A' = N ⊓ A ⊔ A' := le_antisymm
      (sup_le (hN.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right)
      (sup_le_sup_right inf_le_left _)
    rw [e, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
  refine ⟨?_, ?_⟩
  · rw [← matrix_linear_eq_lem_11864 N A']
    nth_rw 1 [hN]
    rw [submodule_le_lem_234, ← matrix_linear_eq_lem_11864, lin_indep_submodule_disjoint_exists_lem]
  · rw [← show A ⊔ (N ⊔ A') = ⊤ from top_unique (h.sup_eq_top ▸ sup_le_sup_left le_sup_right A),
      submodule_le_lem_234, ← matrix_linear_eq_lem_11864, key, matrix_linear_eq_lem_11864]

end PlacedTensorLiouville.MatrixLinearNs1650
