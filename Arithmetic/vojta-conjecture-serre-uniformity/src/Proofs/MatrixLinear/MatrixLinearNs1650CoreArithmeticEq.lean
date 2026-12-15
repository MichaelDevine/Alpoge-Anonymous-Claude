module

public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIffPred8

@[expose] public section

open Filter Finsupp
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ}

abbrev core_arithmetic_eq_lem_22754 (p m : ℕ) (r : ℕ → ℕ) : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m := Finsupp.lmapDomain _ _ r

theorem matrix_linear_eq_lem_3402 (r : ℕ → ℕ) (l : ℕ) : core_arithmetic_eq_lem_22754 p m r (convexMeasureDef_40 l) = convexMeasureDef_40 (r l) := Finsupp.mapDomain_single

theorem matrix_linear_eq_lem_7016 (r r' : ℕ → ℕ) : core_arithmetic_eq_lem_22754 p m r ∘ₗ core_arithmetic_eq_lem_22754 p m r' = core_arithmetic_eq_lem_22754 p m (r ∘ r') := (Finsupp.lmapDomain_comp _ _ _ _).symm

theorem matrix_linear_le_lem_248 {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) : core_arithmetic_eq_lem_22754 p m r ∘ₗ core_arithmetic_eq_lem_22754 p m r' = LinearMap.id := by
  rw [matrix_linear_eq_lem_7016, show r ∘ r' = id from funext h, core_arithmetic_eq_lem_22754, Finsupp.lmapDomain_id]

theorem matrix_linear_le_lem_2134 {B : CoreArithmeticNs3798 p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ IsSuppIffPred8 p m S) (h : ∀ l ∈ S, r l ∈ T) :
    B.map (core_arithmetic_eq_lem_22754 p m r) ≤ IsSuppIffPred8 p m T :=
  (Submodule.map_mono hB).trans (matrix_linear_le_of_zmod_lem_2 fun l hl => matrix_linear_eq_lem_3402 r l ▸ supp_le_lem_14 (h l hl))

theorem matrix_linear_iff_lem_594 (B : CoreArithmeticNs3798 p m) : B ≤ IsSuppIffPred8 p m Set.univ := fun _ _ => supp_iff_lem_20.2 fun _ h => absurd trivial h

theorem submodule_supp_zmod_iff_lem {S T : Set ℕ} {v : IsSubmoduleIffPred42 p m} : v ∈ IsSuppIffPred8 p m (S ∩ T) ↔ v ∈ IsSuppIffPred8 p m S ∧ v ∈ IsSuppIffPred8 p m T := by
  rw [IsSuppIffPred8, Finsupp.supported_inter, Submodule.mem_inf]

def MatrixLinearNs1280 (f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (convexMeasureDef_40 l) ∈ IsSuppIffPred8 p m {l' | w' l' = w l}

theorem matrix_linear_eq_lem_7008 {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : MatrixLinearNs1280 (core_arithmetic_eq_lem_22754 p m r) w w' :=
  fun l => matrix_linear_eq_lem_3402 (p := p) (m := m) r l ▸ supp_le_lem_14 (h l)

theorem MatrixLinearNs1280.core_arithmetic_prop_lem_12 {f g : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} {w w' : ℕ → ℤ} (hf : MatrixLinearNs1280 f w w') (hg : MatrixLinearNs1280 g w w') :
    MatrixLinearNs1280 (f - g) w w' := fun l => sub_mem (hf l) (hg l)

theorem MatrixLinearNs1280.smul {f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} {w w' : ℕ → ℤ} (hf : MatrixLinearNs1280 f w w')
    (c : ZMod (p ^ (m + 1))) : MatrixLinearNs1280 (c • f) w w' := fun l => Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

namespace MatrixLinearNs850
variable (X) in
def ConvexMeasureNs1716 (w : ℕ → ℤ) (B : CoreArithmeticNs3798 p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ IsSuppIffPred8 p m {l | k l = w l} → X.MatrixLinearNs1816 k B

namespace ConvexMeasureNs1716
variable {w w' : ℕ → ℤ} {B B' : CoreArithmeticNs3798 p m} {f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m}

theorem convexMeasureDef_16 {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ IsSuppIffPred8 p m {l | k l = w l}) (h : X.MatrixLinearNs1816 k B) : X.ConvexMeasureNs1716 w B :=
  ⟨hB, fun _ e' => h.congr hB fun _ core_arithmetic_eq_lem_15176 =>
    supp_zmod_le_lem_2 (fun _ hl => hl.1.trans hl.2.symm) (submodule_supp_zmod_iff_lem.2 ⟨e core_arithmetic_eq_lem_15176, e' core_arithmetic_eq_lem_15176⟩)⟩

theorem matrix_linear_eq_lem_11466 {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.MatrixLinearNs1816 k B) : X.ConvexMeasureNs1716 k B :=
  convexMeasureDef_16 hB (fun _ _ => supp_iff_lem_20.2 fun _ hl => absurd rfl hl) h

theorem abs_le_lem_1374 {k : ℕ →₀ ℤ} (h : X.ConvexMeasureNs1716 k B) : X.MatrixLinearNs1816 k B := h.2 k fun _ _ => supp_iff_lem_20.2 fun _ hl => absurd rfl hl

theorem congr (h : X.ConvexMeasureNs1716 w B) (e : B ≤ IsSuppIffPred8 p m {l | w l = w' l}) : X.ConvexMeasureNs1716 w' B :=
  ⟨h.1, fun k e' => h.2 k fun _ core_arithmetic_eq_lem_15176 =>
    supp_zmod_le_lem_2 (fun _ hl => hl.1.trans hl.2.symm) (submodule_supp_zmod_iff_lem.2 ⟨e' core_arithmetic_eq_lem_15176, e core_arithmetic_eq_lem_15176⟩)⟩

theorem IsMvpolyPolySuppLePred16 (hB : B.FG) {c : ℤ} (e : B ≤ IsSuppIffPred8 p m {l | w l = c}) : X.ConvexMeasureNs1716 w B :=
  ⟨hB, fun _ e' => .matrix_linear_eq_lem_820 (.inl hB) <| matrix_linear_eq_lem_6092 (c := c) fun _ core_arithmetic_eq_lem_15176 =>
    supp_zmod_le_lem_2 (fun _ hl => hl.1.trans hl.2) (submodule_supp_zmod_iff_lem.2 ⟨e' core_arithmetic_eq_lem_15176, e core_arithmetic_eq_lem_15176⟩)⟩

theorem IsWittSubspaceLePred2 : X.ConvexMeasureNs1716 w ⊥ := IsMvpolyPolySuppLePred16 Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.ConvexMeasureNs1716 w B) (h' : X.ConvexMeasureNs1716 w' B) : X.ConvexMeasureNs1716 (w + w') B := by
  obtain ⟨s, hs⟩ := matrix_linear_le_lem_1228 h.1
  obtain ⟨k, hk⟩ := sum_le_lem_96 s w
  obtain ⟨k', hk'⟩ := sum_le_lem_96 s w'
  refine convexMeasureDef_16 h.1 (hs.trans (supp_zmod_le_lem_2 fun l hl => ?_))
    ((h.2 k (hs.trans (supp_zmod_le_lem_2 hk))).add (h'.2 k' (hs.trans (supp_zmod_le_lem_2 hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)

theorem core_arithmetic_prop_lem_2 (h : X.ConvexMeasureNs1716 w B) (T : Set ℕ) : X.ConvexMeasureNs1716 w (B ⊓ IsSuppIffPred8 p m T) := by
  classical
  obtain ⟨s, hs⟩ := matrix_linear_le_lem_1228 h.1
  obtain ⟨k, hk⟩ := sum_le_lem_96 s w
  have e : B ⊓ IsSuppIffPred8 p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ IsSuppIffPred8 p m T := by
    refine le_antisymm (fun v core_arithmetic_eq_lem_15176 => ⟨core_arithmetic_eq_lem_15176.1, ?_⟩) (inf_le_inf_left _ (supp_zmod_le_lem_2 fun l hl => by simp [hl]))
    refine supp_zmod_le_lem_2 (fun l hl => ?_) (submodule_supp_zmod_iff_lem.2 ⟨hs core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1, hT⟩))
  exact convexMeasureDef_16 (matrix_linear_eq_lem_6962 h.1 inf_le_left) (inf_le_left.trans (hs.trans (supp_zmod_le_lem_2 hk)))
    (e ▸ (h.2 k (hs.trans (supp_zmod_le_lem_2 hk))).core_arithmetic_prop_lem_2 h.1 _)

theorem matrix_linear_prop_of_disjoint_abs_lem_2 (h : X.ConvexMeasureNs1716 w B) {s t : Finset ℕ} (hs : B ≤ IsSuppIffPred8 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (convexMeasureDef_40 l) ∈ IsSuppIffPred8 p m (t ∩ {l' | w l' = w l})) : X.ConvexMeasureNs1716 w (B.map f) := by
  obtain ⟨k, hk⟩ := sum_le_lem_96 (s ∪ t) w
  have matrix_linear_exists_of_surj_lem : ∀ l ∈ s, k l = w l := fun l hl => hk l (Finset.mem_union_left _ hl)
  have core_arithmetic_eq_lem_17526 : ∀ l ∈ t, k l = w l := fun l hl => hk l (Finset.mem_union_right _ hl)
  refine convexMeasureDef_16 (h.1.map f) ((Submodule.map_mono hs).trans (matrix_linear_le_of_zmod_lem_2 fun l hl => ?_))
    (MatrixLinearNs1816.matrix_linear_prop_of_disjoint_abs_lem_2 h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (supp_zmod_le_lem_2 matrix_linear_exists_of_surj_lem))))
  · exact supp_zmod_le_lem_2 (fun l' hl' => core_arithmetic_eq_lem_17526 l' hl'.1) (hf l hl)
  · exact supp_zmod_le_lem_2 (fun l' hl' => Finset.disjoint_right.1 d hl'.1) (hf l hl)
  · exact supp_zmod_le_lem_2 (fun l' hl' => (core_arithmetic_eq_lem_17526 l' hl'.1).trans (hl'.2.trans (matrix_linear_exists_of_surj_lem l hl).symm)) (hf l hl)

theorem matrix_linear_prop_of_disjoint_abs_lem (h : X.ConvexMeasureNs1716 w B) {s t : Finset ℕ} (hs : B ≤ IsSuppIffPred8 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (convexMeasureDef_40 l) ∈ IsSuppIffPred8 p m (t ∩ {l' | w' l' = w l})) : X.ConvexMeasureNs1716 w' (B.map f) := by
  have h₁ : X.ConvexMeasureNs1716 (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (supp_zmod_le_lem_2 fun l (hl : l ∈ s) => (ite_eq_left hl).symm))
  have off : ∀ l ∈ t, (if l ∈ s then w l else w' l) = w' l := fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.matrix_linear_prop_of_disjoint_abs_lem_2 hs d fun l hl => supp_zmod_le_lem_2 ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1, (off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (matrix_linear_le_of_zmod_lem_2 fun l hl => supp_zmod_le_lem_2 (fun l' hl' => off l' hl'.1) (hf l hl))

theorem map (h : X.ConvexMeasureNs1716 w B) (hf : MatrixLinearNs1280 f w w') : X.ConvexMeasureNs1716 w' (B.map f) := by
  obtain ⟨s, hs⟩ := matrix_linear_le_lem_1228 h.1
  set t := s.biUnion fun l => (f (convexMeasureDef_40 l)).support
  set N := (s ∪ t).sup id + 1
  have lt : ∀ l ∈ s ∪ t, l < N := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)
  have d : ∀ u ⊆ s ∪ t, Disjoint u (s.image (· + N)) := fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁ : X.ConvexMeasureNs1716 (fun l => w (l - N)) (B.map (core_arithmetic_eq_lem_22754 p m (· + N))) :=
    h.matrix_linear_prop_of_disjoint_abs_lem hs (d s Finset.subset_union_left) fun l hl => matrix_linear_eq_lem_3402 (p := p) (m := m) (· + N) l ▸
      supp_le_lem_14 ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ : X.ConvexMeasureNs1716 w' ((B.map (core_arithmetic_eq_lem_22754 p m (· + N))).map (f ∘ₗ core_arithmetic_eq_lem_22754 p m (· - N))) := by
    refine h₁.matrix_linear_prop_of_disjoint_abs_lem (s := s.image (· + N)) (matrix_linear_le_lem_2134 hs fun l hl => Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [LinearMap.comp_apply, matrix_linear_eq_lem_3402, Nat.add_sub_cancel]
    exact submodule_supp_zmod_iff_lem.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (convexMeasureDef_40 l)).support) ha)), hf a⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc, matrix_linear_le_lem_248 (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂

theorem matrix_linear_eq_of_disjoint_lem (h : X.ConvexMeasureNs1716 w B) (h' : X.ConvexMeasureNs1716 w B') (d : Disjoint B B') : X.ConvexMeasureNs1716 w (B ⊔ B') :=
  ⟨h.1.sup h'.1, fun k e => MatrixLinearNs1816.abs_eq_lem_14 (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩

theorem abs_eq_lem_14 (h : X.ConvexMeasureNs1716 w B) (h' : X.ConvexMeasureNs1716 w B') : X.ConvexMeasureNs1716 w (B ⊔ B') := by
  have e₀ : ∀ l, 2 * l / 2 = l := fun l => by omega
  have e₁ : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h₀ : X.ConvexMeasureNs1716 (fun l => w (l / 2)) (B.map (core_arithmetic_eq_lem_22754 p m (2 * ·))) := h.map (matrix_linear_eq_lem_7008 fun l => by rw [e₀])
  have h₁ : X.ConvexMeasureNs1716 (fun l => w (l / 2)) (B'.map (core_arithmetic_eq_lem_22754 p m (2 * · + 1))) := h'.map (matrix_linear_eq_lem_7008 fun l => by rw [e₁])
  have d : Disjoint (B.map (core_arithmetic_eq_lem_22754 p m (2 * ·))) (B'.map (core_arithmetic_eq_lem_22754 p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s := {l | l % 2 = 0}) (t := {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a : l % 2 = 0) (b : l % 2 = 1) => by omega)).mono
      (matrix_linear_le_lem_2134 (matrix_linear_iff_lem_594 B) fun l _ => show 2 * l % 2 = 0 by omega)
      (matrix_linear_le_lem_2134 (matrix_linear_iff_lem_594 B') fun l _ => show (2 * l + 1) % 2 = 1 by omega)
  have key := (h₀.matrix_linear_eq_of_disjoint_lem h₁ d).map (w' := w) (matrix_linear_eq_lem_7008 (r := (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, matrix_linear_le_lem_248 e₀, matrix_linear_le_lem_248 e₁,
    Submodule.map_id, Submodule.map_id] at key

theorem abs_eq_lem_438 (s : Finset ℕ) : X.ConvexMeasureNs1716 w (IsSuppIffPred8 p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [IsSuppIffPred8] using IsWittSubspaceLePred2
  | insert a s _ ih =>
    have e : IsSuppIffPred8 p m (insert a s : Finset ℕ) = coreArithmeticDef_62 (convexMeasureDef_40 a) ⊔ IsSuppIffPred8 p m s := by
      rw [IsSuppIffPred8, IsSuppIffPred8, Finset.coe_insert, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
        Set.image_insert_eq, Submodule.span_insert]
    rw [e]
    exact (IsMvpolyPolySuppLePred16 (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (supp_le_lem_14 rfl))).abs_eq_lem_14 ih
end ConvexMeasureNs1716
end MatrixLinearNs850
end PlacedTensorLiouville.MatrixLinearNs1650
