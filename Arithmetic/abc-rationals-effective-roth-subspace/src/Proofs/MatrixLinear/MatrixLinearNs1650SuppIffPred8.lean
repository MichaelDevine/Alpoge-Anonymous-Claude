module

public import Proofs.MatrixLinear.MatrixLinearNs1650Over
public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14

@[expose] public section

open Filter Finsupp
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ}

abbrev IsSuppIffPred8 (p m : ℕ) (S : Set ℕ) : CoreArithmeticNs3798 p m := Finsupp.supported _ _ S

theorem supp_iff_lem_20 {S : Set ℕ} {v : IsSubmoduleIffPred42 p m} : v ∈ IsSuppIffPred8 p m S ↔ ∀ l, l ∉ S → v l = 0 := Finsupp.mem_supported' _ _

theorem supp_le_lem_14 {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) ∈ IsSuppIffPred8 p m S :=
  Finsupp.single_mem_supported _ _ h

theorem supp_zmod_le_lem_2 {S T : Set ℕ} (h : S ⊆ T) : IsSuppIffPred8 p m S ≤ IsSuppIffPred8 p m T := Finsupp.supported_mono h

theorem matrix_linear_le_of_zmod_lem_2 {S : Set ℕ} {f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} {N : CoreArithmeticNs3798 p m}
    (h : ∀ l ∈ S, f (convexMeasureDef_40 l) ∈ N) : (IsSuppIffPred8 p m S).map f ≤ N := by
  rw [IsSuppIffPred8, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem matrix_linear_eq_of_zmod_lem {B : CoreArithmeticNs3798 p m} {f g : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} (h : ∀ v ∈ B, f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)

theorem matrix_linear_le_lem_1228 {B : CoreArithmeticNs3798 p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ IsSuppIffPred8 p m s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v core_arithmetic_eq_lem_15176 => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support core_arithmetic_eq_lem_15176))

theorem sum_le_lem_96 (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def core_arithmetic_prop_of_tendsto_lem_2 (S : Set ℕ) [DecidablePred (· ∈ S)] : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem matrix_linear_mem_lem_1018 (S : Set ℕ) [DecidablePred (· ∈ S)] (v : IsSubmoduleIffPred42 p m) (l : ℕ) :
    core_arithmetic_prop_of_tendsto_lem_2 S v l = if l ∈ S then v l else 0 := rfl

theorem matrix_linear_eq_zero_lem_1552 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : IsSubmoduleIffPred42 p m} (h : v ∈ IsSuppIffPred8 p m S) : core_arithmetic_prop_of_tendsto_lem_2 S v = v := by
  ext l
  rw [matrix_linear_mem_lem_1018]
  split_ifs with hl
  · rfl
  · exact (supp_iff_lem_20.1 h l hl).symm

theorem matrix_linear_eq_zero_lem_1052 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : IsSubmoduleIffPred42 p m} (h : v ∈ IsSuppIffPred8 p m Sᶜ) : core_arithmetic_prop_of_tendsto_lem_2 S v = 0 := by
  ext l
  rw [matrix_linear_mem_lem_1018]
  split_ifs with hl
  · exact supp_iff_lem_20.1 h l (not_not.2 hl)
  · rfl

theorem zmod_eventually_lem_4 (a : ℕ) (v : IsSubmoduleIffPred42 p m) (l : ℕ) : matrix_linear_iff_of_submodule_lem_24 a v l = if l = a then 0 else v l := by
  by_cases h : l = a <;> simp [matrix_linear_iff_of_submodule_lem_24, h]

def zmodDef_266 (φ : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m) (h2 : ∀ v, φ (φ v) = 0) (h0 : ∀ᶠ l in atTop, φ (convexMeasureDef_40 l) = 0) :
    MatrixLinearNs806 p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change convexMeasureDef_40 l + φ (convexMeasureDef_40 l) = convexMeasureDef_40 l
      rw [hl, add_zero]⟩

theorem matrix_linear_prop_of_zmod_lem_8 {φ : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (convexMeasureDef_40 l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (convexMeasureDef_40 l) ∈ suppAbsDef p m k (k l)) :
    MatrixLinearNs614 (zmodDef_266 φ h2 h0) k k := by
  intro c
  have hφ : ∀ v ∈ suppAbsDef p m k c, φ v ∈ suppAbsDef p m k c := fun v core_arithmetic_eq_lem_15176 =>
    matrix_linear_le_of_zmod_lem_2 (S := {l | k l = c}) (fun l (hl : k l = c) => hl ▸ hk l) ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  refine le_antisymm ?_ fun v core_arithmetic_eq_lem_15176 => ⟨v - φ v, sub_mem core_arithmetic_eq_lem_15176 (hφ v core_arithmetic_eq_lem_15176), ?_⟩
  · rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    exact add_mem core_arithmetic_eq_lem_15176 (hφ v core_arithmetic_eq_lem_15176)
  · exact (zmodDef_266 φ h2 h0).1.apply_symm_apply v

variable [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

theorem matrix_linear_eq_lem_6962 {N N' : CoreArithmeticNs3798 p m} (h : N'.FG) (le : N ≤ N') : N.FG := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.of_le le

namespace MatrixLinearNs850
namespace MatrixLinearNs1816
variable {k k' : ℕ →₀ ℤ} {B : CoreArithmeticNs3798 p m}

theorem congr (hB : B.FG) (e : B ≤ IsSuppIffPred8 p m {l | k l = k' l}) (h : X.MatrixLinearNs1816 k B) : X.MatrixLinearNs1816 k' B := by
  have h0 : X.MatrixLinearNs1816 (k' - k) B := matrix_linear_eq_lem_820 (.inl hB) <| matrix_linear_eq_lem_6092 (c := 0) <|
    e.trans <| supp_zmod_le_lem_2 fun l (hl : k l = k' l) => show (k' - k) l = 0 by simp [hl]
  simpa using h.add h0

theorem matrix_linear_eq_zero_of_det_lem (hB : B.FG) (h : X.MatrixLinearNs1816 k B) (s : Finset ℕ) : X.MatrixLinearNs1816 k (B.map (core_arithmetic_prop_of_tendsto_lem_2 (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (core_arithmetic_prop_of_tendsto_lem_2 (↑(∅ : Finset ℕ))ᶜ : IsSubmoduleIffPred42 p m →ₗ[_] _) = LinearMap.id := by
      ext1 v; ext1; ext l; simp [matrix_linear_mem_lem_1018]
    rwa [this, Submodule.map_id]
  | insert a s _ ih =>
    have e : (core_arithmetic_prop_of_tendsto_lem_2 (↑(insert a s))ᶜ : IsSubmoduleIffPred42 p m →ₗ[_] _) = matrix_linear_iff_of_submodule_lem_24 a ∘ₗ core_arithmetic_prop_of_tendsto_lem_2 (↑s)ᶜ := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl : l = a <;> simp [matrix_linear_mem_lem_1018, zmod_eventually_lem_4, hl]
    rw [e, Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine supp_iff_lem_20.2 fun l hl => ?_
    by_cases hla : l = a
    · simp [zmod_eventually_lem_4, hla]
    · exact absurd (Finsupp.erase_ne hla) hl

theorem core_arithmetic_prop_lem_2 (hB : B.FG) (h : X.MatrixLinearNs1816 k B) (s : Finset ℕ) : X.MatrixLinearNs1816 k (B ⊓ IsSuppIffPred8 p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa [IsSuppIffPred8] using h
  | insert a s _ ih =>
    have e : B ⊓ IsSuppIffPred8 p m (↑(insert a s))ᶜ = B ⊓ IsSuppIffPred8 p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, supp_iff_lem_20, zmod_iff_lem_72, Set.mem_compl_iff, not_not, Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.convex_measure_prop_lem_8 (matrix_linear_eq_lem_6962 hB inf_le_left) a).congr (matrix_linear_eq_lem_6962 hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, core_arithmetic_eq_lem_15176⟩
    refine supp_iff_lem_20.2 fun l hl => ?_
    by_cases hla : l = a
    · exact hla ▸ zmod_iff_lem_72.1 core_arithmetic_eq_lem_15176
    · exact absurd (Finsupp.erase_ne hla) hl

theorem matrix_linear_prop_of_disjoint_abs_lem_2 (hB : B.FG) {s : Finset ℕ} (hs : B ≤ IsSuppIffPred8 p m s) {f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m}
    (hf : ∀ l ∈ s, f (convexMeasureDef_40 l) ∈ IsSuppIffPred8 p m (↑s)ᶜ) (hk : ∀ l ∈ s, f (convexMeasureDef_40 l) ∈ suppAbsDef p m k (k l)) (h : X.MatrixLinearNs1816 k B) :
    X.MatrixLinearNs1816 k (B.map f) := by
  set φ : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m := f ∘ₗ core_arithmetic_prop_of_tendsto_lem_2 (↑s) with hφ
  have off : ∀ l, l ∉ s → φ (convexMeasureDef_40 l) = 0 := fun l hl => by
    rw [hφ, LinearMap.comp_apply, matrix_linear_eq_zero_lem_1052 (supp_le_lem_14 hl), map_zero]
  have on : ∀ v ∈ IsSuppIffPred8 p m s, φ v = f v := fun v core_arithmetic_eq_lem_15176 => by rw [hφ, LinearMap.comp_apply, matrix_linear_eq_zero_lem_1552 core_arithmetic_eq_lem_15176]
  have im : ∀ v, φ v ∈ IsSuppIffPred8 p m (↑s)ᶜ := fun v =>
    matrix_linear_le_of_zmod_lem_2 hf ⟨core_arithmetic_prop_of_tendsto_lem_2 (↑s) v, supp_iff_lem_20.2 fun l hl => by rw [matrix_linear_mem_lem_1018, ite_eq_right hl], rfl⟩
  have h2 : ∀ v, φ (φ v) = 0 := fun v => by
    rw [hφ, LinearMap.comp_apply, matrix_linear_eq_zero_lem_1052 (im v), map_zero]
  have h0 : ∀ᶠ l in atTop, φ (convexMeasureDef_40 l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f := id) hs).not_gt hl
  have hk' : ∀ l, φ (convexMeasureDef_40 l) ∈ suppAbsDef p m k (k l) := fun l => by
    by_cases hl : l ∈ s
    · exact on _ (supp_le_lem_14 hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key : X.MatrixLinearNs1816 k ((B.map (LinearMap.id + φ)).map (core_arithmetic_prop_of_tendsto_lem_2 (↑s)ᶜ)) :=
    (h.map (matrix_linear_prop_of_zmod_lem_8 h2 h0 hk') (.inl hB)).matrix_linear_eq_zero_of_det_lem (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine matrix_linear_eq_of_zmod_lem (fun v core_arithmetic_eq_lem_15176 => ?_) ▸ key
  change core_arithmetic_prop_of_tendsto_lem_2 (↑s)ᶜ (v + φ v) = f v
  rw [map_add, matrix_linear_eq_zero_lem_1552 (im v), matrix_linear_eq_zero_lem_1052 (by simpa using hs core_arithmetic_eq_lem_15176), zero_add, on v (hs core_arithmetic_eq_lem_15176)]
end MatrixLinearNs1816
end MatrixLinearNs850
end PlacedTensorLiouville.MatrixLinearNs1650
