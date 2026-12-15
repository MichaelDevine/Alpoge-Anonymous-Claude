module

public import Proofs.MatrixLinear.MatrixLinearNs1650OverPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14Part2

@[expose] public section

open Filter Finsupp
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ}

abbrev IsSuppIffPred8 (p m : ℕ) (S : Set ℕ) : CoreArithmeticNs3798 p m := Finsupp.supported _ _ S

theorem supp_iff_lem_20 {S : Set ℕ} {v : IsSubmoduleIffPred42 p m} : v ∈ IsSuppIffPred8 p m S ↔ ∀ l, l ∉ S → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem supp_le_lem_14 {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) ∈ IsSuppIffPred8 p m S :=
  Finsupp.single_mem_supported _ _ h

theorem supp_zmod_le_lem_2 {S T : Set ℕ} (h : S ⊆ T) : IsSuppIffPred8 p m S ≤ IsSuppIffPred8 p m T :=
  Finsupp.supported_mono h

theorem matrix_linear_le_of_zmod_lem_2 {S : Set ℕ} {f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} {N : CoreArithmeticNs3798 p m}
    (h : ∀ l ∈ S, f (convexMeasureDef_40 l) ∈ N) : (IsSuppIffPred8 p m S).map f ≤ N := by
  rw [IsSuppIffPred8, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  exact fun _ ⟨l, hl, e⟩ => e ▸ h l hl

theorem matrix_linear_eq_of_zmod_lem {B : CoreArithmeticNs3798 p m} {f g : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m}
    (h : ∀ v ∈ B, f v = g v) : B.map f = B.map g := by
  ext
  exact exists_congr fun y => and_congr_right fun hy => by rw [h y hy]

theorem matrix_linear_le_lem_1228 {B : CoreArithmeticNs3798 p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ IsSuppIffPred8 p m s := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v core_arithmetic_eq_lem_15176 => supp_iff_lem_20.2 fun l hl =>
    Finsupp.notMem_support_iff.1 fun h' => hl (Finset.mem_biUnion.2 ⟨v, core_arithmetic_eq_lem_15176, h'⟩)⟩

theorem sum_le_lem_96 (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def core_arithmetic_prop_of_tendsto_lem_2 (S : Set ℕ) [DecidablePred (· ∈ S)] : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem matrix_linear_mem_lem_1018 (S : Set ℕ) [DecidablePred (· ∈ S)] (v : IsSubmoduleIffPred42 p m) (l : ℕ) :
    core_arithmetic_prop_of_tendsto_lem_2 S v l = if l ∈ S then v l else 0 := rfl

theorem matrix_linear_eq_zero_lem_1552 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : IsSubmoduleIffPred42 p m} (h : v ∈ IsSuppIffPred8 p m S) :
    core_arithmetic_prop_of_tendsto_lem_2 S v = v := by
  ext l
  rw [matrix_linear_mem_lem_1018]
  split_ifs with hl
  exacts [rfl, (supp_iff_lem_20.1 h l hl).symm]

theorem matrix_linear_eq_zero_lem_1052 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : IsSubmoduleIffPred42 p m}
    (h : v ∈ IsSuppIffPred8 p m Sᶜ) : core_arithmetic_prop_of_tendsto_lem_2 S v = 0 := by
  ext l
  rw [matrix_linear_mem_lem_1018]
  split_ifs with hl
  exacts [supp_iff_lem_20.1 h l (not_not.2 hl), rfl]

theorem zmod_eventually_lem_4 (a : ℕ) (v : IsSubmoduleIffPred42 p m) (l : ℕ) : matrix_linear_iff_of_submodule_lem_24 a v l = if l = a then 0 else v l := by
  rcases eq_or_ne l a with rfl | h
  · simp [matrix_linear_iff_of_submodule_lem_24]
  · simp [matrix_linear_iff_of_submodule_lem_24, Finsupp.single_apply, h, h.symm]

def zmodDef_266 (φ : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m) (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (convexMeasureDef_40 l) = 0) : MatrixLinearNs806 p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change convexMeasureDef_40 l + φ (convexMeasureDef_40 l) = convexMeasureDef_40 l
      rw [hl, add_zero]⟩

theorem matrix_linear_prop_of_zmod_lem_8 {φ : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (convexMeasureDef_40 l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (convexMeasureDef_40 l) ∈ suppAbsDef p m k (k l)) :
    MatrixLinearNs614 (zmodDef_266 φ h2 h0) k k := fun c => by
  have hN : ∀ v ∈ suppAbsDef p m k c, φ v ∈ suppAbsDef p m k c := fun v core_arithmetic_eq_lem_15176 =>
    matrix_linear_le_of_zmod_lem_2 (S := {l | k l = c}) (fun l hl => hl ▸ hk l) (Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176)
  refine submodule_eq_lem_230 fun v => ⟨fun h => ?_, fun h => add_mem h (hN v h)⟩
  change v + φ v ∈ _ at h
  simpa [h2] using sub_mem h (hN _ h)

variable [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

theorem matrix_linear_eq_lem_6962 {N N' : CoreArithmeticNs3798 p m} (h : N'.FG) (le : N ≤ N') : N.FG :=
  Submodule.FG.of_le h le

namespace MatrixLinearNs850
namespace MatrixLinearNs1816
variable {k k' : ℕ →₀ ℤ} {B : CoreArithmeticNs3798 p m}

theorem congr (hB : B.FG) (e : B ≤ IsSuppIffPred8 p m {l | k l = k' l}) (h : X.MatrixLinearNs1816 k B) :
    X.MatrixLinearNs1816 k' B := by
  simpa using h.add (matrix_linear_eq_lem_820 (.inl hB) (matrix_linear_eq_lem_6092 (c := 0) fun v core_arithmetic_eq_lem_15176 =>
    supp_iff_lem_14.2 fun l hl => supp_iff_lem_20.1 (e core_arithmetic_eq_lem_15176) l fun h' => hl (by simp [show k l = k' l from h']))
    : X.MatrixLinearNs1816 (k' - k) B)

theorem matrix_linear_eq_zero_of_det_lem (hB : B.FG) (h : X.MatrixLinearNs1816 k B) (s : Finset ℕ) : X.MatrixLinearNs1816 k (B.map (core_arithmetic_prop_of_tendsto_lem_2 (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    convert h using 1
    rw [matrix_linear_eq_of_zmod_lem (g := LinearMap.id) fun v _ => by ext l; simp [matrix_linear_mem_lem_1018], Submodule.map_id]
  | insert a s ha ih =>
    convert (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_ using 1
    · rw [← Submodule.map_comp]
      refine matrix_linear_eq_of_zmod_lem fun v _ => ?_
      ext l
      by_cases hl : l = a <;> by_cases hs : l ∈ s <;> simp [matrix_linear_mem_lem_1018, zmod_eventually_lem_4, hl, hs]
    · rintro _ ⟨v, -, rfl⟩
      refine supp_iff_lem_20.2 fun l hl => ?_
      obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
      simp [zmod_eventually_lem_4]

theorem core_arithmetic_prop_lem_2 (hB : B.FG) (h : X.MatrixLinearNs1816 k B) (s : Finset ℕ) : X.MatrixLinearNs1816 k (B ⊓ IsSuppIffPred8 p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    have e : B ⊓ IsSuppIffPred8 p m (↑(insert a s))ᶜ = B ⊓ IsSuppIffPred8 p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, supp_iff_lem_20, zmod_iff_lem_72, Set.mem_compl_iff, not_not,
        Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
      exact ⟨fun ⟨core_arithmetic_eq_lem_15176, h⟩ => ⟨⟨core_arithmetic_eq_lem_15176, fun l hl => h l (.inr hl)⟩, h a (.inl rfl)⟩,
        fun ⟨⟨core_arithmetic_eq_lem_15176, h⟩, ha⟩ => ⟨core_arithmetic_eq_lem_15176, fun l hl => hl.elim (· ▸ ha) (h l)⟩⟩
    rw [e]
    refine (ih.convex_measure_prop_lem_8 (matrix_linear_eq_lem_6962 hB inf_le_left) a).congr
      (matrix_linear_eq_lem_6962 hB (inf_le_left.trans inf_le_left)) fun v core_arithmetic_eq_lem_15176 => supp_iff_lem_20.2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
    exact zmod_iff_lem_72.1 core_arithmetic_eq_lem_15176.2

theorem matrix_linear_prop_of_disjoint_abs_lem_2 (hB : B.FG) {s : Finset ℕ} (hs : B ≤ IsSuppIffPred8 p m s)
    {f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} (hf : ∀ l ∈ s, f (convexMeasureDef_40 l) ∈ IsSuppIffPred8 p m (↑s)ᶜ)
    (hk : ∀ l ∈ s, f (convexMeasureDef_40 l) ∈ suppAbsDef p m k (k l)) (h : X.MatrixLinearNs1816 k B) : X.MatrixLinearNs1816 k (B.map f) := by
  have fs : ∀ {w : IsSubmoduleIffPred42 p m}, w ∈ IsSuppIffPred8 p m s → f w ∈ IsSuppIffPred8 p m (↑s)ᶜ := fun hw =>
    matrix_linear_le_of_zmod_lem_2 hf (Submodule.mem_map_of_mem hw)
  have sumDef_80 : ∀ w : IsSubmoduleIffPred42 p m, core_arithmetic_prop_of_tendsto_lem_2 (↑s) w ∈ IsSuppIffPred8 p m s := fun w =>
    supp_iff_lem_20.2 fun _ hl => if_neg hl
  have h2 : ∀ v, (f ∘ₗ core_arithmetic_prop_of_tendsto_lem_2 (↑s)) ((f ∘ₗ core_arithmetic_prop_of_tendsto_lem_2 (↑s)) v) = 0 := fun v => by
    simp only [LinearMap.comp_apply]
    rw [matrix_linear_eq_zero_lem_1052 (fs (sumDef_80 v)), map_zero]
  have h0 : ∀ᶠ l in atTop, (f ∘ₗ core_arithmetic_prop_of_tendsto_lem_2 (↑s)) (convexMeasureDef_40 l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => by
      rw [LinearMap.comp_apply, matrix_linear_eq_zero_lem_1052 (supp_le_lem_14 (S := (↑s)ᶜ)
        fun h => (Finset.le_sup (f := id) h).not_gt hl), map_zero]
  have hg : MatrixLinearNs614 (zmodDef_266 _ h2 h0) k k := matrix_linear_prop_of_zmod_lem_8 h2 h0 fun l => by
    by_cases hl : l ∈ s
    · rw [LinearMap.comp_apply, matrix_linear_eq_zero_lem_1552 (supp_le_lem_14 (S := ↑s) hl)]
      exact hk l hl
    · rw [LinearMap.comp_apply, matrix_linear_eq_zero_lem_1052 (supp_le_lem_14 (S := (↑s)ᶜ) hl), map_zero]
      exact zero_mem _
  convert (h.map hg (.inl hB)).matrix_linear_eq_zero_of_det_lem (hB.map _) s using 1
  rw [← Submodule.map_comp]
  refine matrix_linear_eq_of_zmod_lem fun v core_arithmetic_eq_lem_15176 => ?_
  have hv' := hs core_arithmetic_eq_lem_15176
  change f v = core_arithmetic_prop_of_tendsto_lem_2 (↑s)ᶜ (v + (f ∘ₗ core_arithmetic_prop_of_tendsto_lem_2 ↑s) v)
  rw [LinearMap.comp_apply, matrix_linear_eq_zero_lem_1552 hv', map_add,
    matrix_linear_eq_zero_lem_1052 (by rwa [compl_compl]), zero_add, matrix_linear_eq_zero_lem_1552 (fs hv')]
end MatrixLinearNs1816
end MatrixLinearNs850
end PlacedTensorLiouville.MatrixLinearNs1650
